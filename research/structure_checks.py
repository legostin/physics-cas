"""Study 025. Verify the data generators, adversarial corners and transfer to 024."""

import argparse
import tomllib
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path

import sympy as sp

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.realization import residues
from physics_cas.synthesis_lean import THEOREM
from physics_cas.transfer import Apparatus
from physics_cas.validated import ONE, ZERO
from physics_cas.yukawa import point, render
from research import portals_checks

ROOT = Path(__file__).resolve().parents[1]
CASES = ("gravity", "hidden", "nonlocal")
LEMMAS = tuple("Structure." + x for x in ("count", "atom", "upper", "ratio", "enclose"))
Q = sp.Rational


def check(ok):
    if not ok:
        raise ArithmeticError("Независимая проверка 025 не прошла")


def experiment(name):
    return tomllib.loads((ROOT / "examples" / "structure" / (name + ".toml")).read_text())


def generator(name):
    if name == "gravity":

        def g(x):
            return F(1, x) + F(1, 3 * (x + 1)) - F(4, 3 * (x + 4))

        check(F(experiment(name)["structure"]["tests"][0]["expected"]) == 2 * g(9) + F(3, 9))
        return [[x, g(x), 0, F(-1, x)] for x in range(1, 7)]
    if name == "nonlocal":
        return [[x, F(6, x * 8 ** (x - 6))] for x in range(6, 12)]
    # Project the original coupled action at its stationary point through
    # the inverse of z I + Hessian. Do not use its eigenvectors.
    rotation = sp.Matrix([[3, 4], [4, -3]]) / 5
    h = rotation * sp.diag(Q(9, 100), 25) * rotation.T
    vertices = sp.Matrix([[2, 2], [0, -3]])
    direct = sp.Matrix([[Q(1, 7), Q(-2, 3)], [Q(-2, 3), Q(1, 9)]])
    rows = []
    for x in [Q(1, 4), Q(1, 2), 1, 2, 4, 9]:
        f = (
            direct
            + vertices.T * (h + x * sp.eye(2)).inv() * vertices
            - sp.diag(0, Q(1, 9 * (x + 1)))
        )
        rows.append([x, f[0, 0], f[0, 1], f[1, 1]])
    return rows


def corners(report):
    """Explicit enumeration instead of interval arithmetic or polynomial minors."""
    spec = report["input"]["structure"]
    values = [F(row[1]) for row in spec["samples"]]
    check([F(v[0]) for v in spec["errors"]] == [v / 100 for v in values])
    extrapolated = []
    strict = []
    for signs in product((-1, 1), repeat=6):
        y = [v * (100 + s) / 100 for v, s in zip(values, signs, strict=True)]
        for k in range(7):
            extrapolated.append(
                sum((-1) ** (5 - i) * comb(6, i) * F(6 + i, 12) ** k * y[i] for i in range(6))
            )
            if k < 6:
                strict.append(sum((-1) ** i * comb(5, i) * (6 + i) ** k * y[i] for i in range(6)))
    check(min(strict) > 0)
    result = report["structure"]
    test = result["tests"][0]
    check(test["excludes_cap"] and max(extrapolated) < 0)
    check(list(map(F, test["envelope"])) == [min(extrapolated), max(extrapolated)])
    check(result["lower"]["distinct_poles"] == 6 and result["status"] == "MINIMAL")
    check([result["lower"][k] for k in ("positive", "negative")] == [3, 3])
    (dressed,) = result["dressing"]["models"]
    prediction = F(6, 12 * 8**6)
    check(dressed["ratio"] == "1/8" and F(dressed["tests"][0]["prediction"]) == prediction)
    check(dressed["tests"][0]["matches"])
    cert = test["single_dressed_pole"]
    lo, hi = map(F, cert["interval"])
    check(0 < lo <= prediction <= hi)
    check(F(spec["tests"][0]["expected"]) == prediction)
    check(F(spec["tests"][0]["error"]) == prediction / 100)
    return {
        "corners": 64,
        "polynomial_tests": len(strict),
        "forecast_tests": len(extrapolated),
        "max_local": str(max(extrapolated)),
        "one_dressed_pole": cert["interval"],
        "prediction": str(prediction),
    }


def transfer(report):
    """Calibrate one offset, then a gain and an affine background. Freeze before testing."""
    data = portals_checks.experiment("blind")
    check([d["samples"] for d in data["portals"]["experiments"]] == portals_checks.synthetic())
    check(report["input"]["channels"] == data["channels"])
    bodies = {
        name: [Q(body[c]) for c in data["channels"]] for name, body in data["composition"].items()
    }
    fields = report["structure"]["action"]["fields"]
    modes = residues(fields)
    check(set(modes) == {Q(9, 100), 1, 25})
    curves = []
    for j, spec in enumerate(data["portals"]["experiments"]):
        app = Apparatus.read(spec, bodies)
        rows = [tuple(map(Q, row)) for row in spec["samples"]]
        x0, x1 = rows[0][0], rows[-1][0]
        t = [point((x - x0) / (x1 - x0)) for x, _, _ in rows]
        values = [
            sum(
                (
                    app.response(sp.sqrt(mu) / 150, r, x, force=spec["kind"] == "force")
                    for mu, r in modes.items()
                ),
                ZERO,
            )
            * point(10**14)
            for x, _, _ in rows
        ]
        y = [point(v) for _, v, _ in rows]
        if j == 0:
            count, gain, slope = 1, ONE, ZERO
        else:
            check(rows[2][0] - rows[1][0] == rows[1][0] - rows[0][0])

            def difference(v):
                return v[0] + point(-2) * v[1] + v[2]

            gain = difference(y) * difference(values).inverse()
            slope = (y[1] + -y[0] + -(gain * (values[1] + -values[0]))) * t[1].inverse()
            count = 3
        offset = y[0] + -(gain * values[0])
        tests = []
        for i in range(count, len(rows)):
            x, center, e = rows[i]
            value = offset + slope * t[i] + gain * values[i]
            lo, hi = value.rational()
            check(center - e <= lo <= hi <= center + e)
            tests.append(
                {
                    "gap_nm": str(x),
                    "prediction": render(value),
                    "max_fraction_of_error": str(max(abs(hi - center), abs(lo - center)) / e),
                }
            )
        curves.append(
            {
                "kind": spec["kind"],
                "calibration_count": count,
                "gain": render(gain),
                "slope": render(slope),
                "offset": render(offset),
                "withheld": tests,
            }
        )
    return curves


def controls(reports):
    for name, report in reports.items():
        check(
            report["input"]["structure"]["samples"]
            == [list(map(str, row)) for row in generator(name)]
        )
        check(report["structure"]["status"] == "MINIMAL")
    g = reports["gravity"]["structure"]
    check(g["minimal_kernel_identified"] and g["tests"][0]["witness_matches"])
    check(g["tests"][0]["witness"] == "244/585")
    check(reports["hidden"]["structure"]["minimal_kernel_identified"])
    return {
        "gravity": g["tests"][0]["witness"],
        "transfer": transfer(reports["hidden"]),
        "nonlocal": corners(reports["nonlocal"]),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    reports = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        reports[name] = run.report
        write_file(args.output / f"{name}.json", encode(run.report))
        src = run.certificate()
        if args.verify:
            verify(
                src + "".join(f"#print axioms {n}\n" for n in LEMMAS), theorem=THEOREM, also=LEMMAS
            )
        write_file(args.output / f"{name}.lean", src)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
