"""Study 026. Reproduce projected observations and cross-check constraints."""

import argparse
import tomllib
from fractions import Fraction as F
from itertools import pairwise, product
from math import isqrt
from pathlib import Path

import sympy as sp

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
CASES = ("sparse", "noisy", "blind", "pion")
LEMMAS = tuple(
    "Probes." + s
    for s in (
        "clear",
        "shared",
        "hinge",
        "average",
        "mixture",
        "segment",
        "monomial",
        "incompatible",
        "shape",
    )
)
# Huber et al., arXiv:0809.3052 Table I. JLab only.
# Q² times 100, F and its experimental, lower and upper model errors times 1000.
JLAB = (
    (60, 433, 17, 36, 137),
    (75, 341, 22, 31, 78),
    (100, 312, 16, 19, 35),
    (160, 233, 14, 10, 13),
    (160, 243, 12, 8, 19),
    (245, 167, 10, 7, 13),
)


def check(ok):
    if not ok:
        raise ArithmeticError("Независимая проверка 026 не прошла")


def experiment(name):
    return tomllib.loads((ROOT / "examples" / "probes" / (name + ".toml")).read_text())


def _gravity(data):
    def model(z, l, r):
        return l[0] * r[0] * (1 / z + 1 / (3 * (z + 1)) - 4 / (3 * (z + 4))) - l[1] * r[1] / z

    summary = {}
    for name in ("sparse", "noisy"):
        report = data[name]
        spec = report["input"]["probes"]
        check(len({r[0] for r in spec["samples"]}) == len(spec["samples"]) == 18)
        error = F(int(name == "noisy"), 10**6)
        for z, l, r, lo, hi, bias in spec["samples"]:
            y = model(F(z), list(map(F, l)), list(map(F, r))) + F(bias[0]) * F(2, 5)
            check(F(lo) == y - error and F(hi) == y + error)
        p = report["probes"]["poles"]
        check(
            p["status"] == "MINIMAL_POLES"
            and p["cap"] == 3
            and p["unique_kernel"] == (not error)
            and p["action"]["bias"] == ["2/5"]
        )
        if error:
            check(
                all(
                    F(l) <= mu <= F(h)
                    for (l, h), mu in zip(p["mass_intervals"], (0, 1, 4), strict=True)
                )
            )
        targets = []
        for (z, l, r), t in zip(spec["queries"], p["forecasts"], strict=True):
            y = model(F(z), list(map(F, l)), list(map(F, r)))
            lo, hi = (F(t[k]["value"]) for k in ("low", "high"))
            check(lo <= y <= hi and (error or lo == hi))
            targets.append({"value": str(y), "width": str(hi - lo)})
        summary[name] = targets
    blind = data["blind"]["probes"]["poles"]
    check(
        blind["forecasts"][0]["status"] == "BLIND"
        and all(blind["forecasts"][1][k]["value"] == "1/5" for k in ("low", "high"))
    )
    return summary


def _readings(report):
    def width(a, b):
        return F(isqrt((a * a + b * b) * 100 - 1) + 1, 10000)

    values = [(F(0), F(1), F(1))] + [
        (F(z, 100), F(y, 1000) - width(a, b), F(y, 1000) + width(a, d)) for z, y, a, b, d in JLAB
    ]
    sample = report["input"]["probes"]["samples"]
    for (x, l, r, lo, hi), (z, a, b) in zip(sample, values, strict=True):
        check(l == r == ["1"] and (F(x), F(lo), F(hi)) == (z, a, b))
    return values


def _curve(values, curve):
    # Compute attained values by exact trapezoids at the actual kinks.
    count = 0
    for row in curve["tests"]:
        z = F(row["z"])
        for mode, side in product(("average", "direct"), ("low", "high")):
            edge = row[mode][side]
            atoms = {F(x): F(p) for x, p in edge["hinges"]}

            def eval_at(t, atoms=atoms):
                return sum(w * (max(0, 1 - t / h) if h else 1) for h, w in atoms.items())

            check(min(atoms.values()) >= 0 and sum(atoms.values()) == 1)
            check(all(a <= eval_at(x) <= b for x, a, b in values))
            knots = sorted({F(0), z, *(h for h in atoms if 0 < h < z)})
            area = sum((r - l) * (eval_at(l) + eval_at(r)) / 2 for l, r in pairwise(knots))
            y = area / z if mode == "average" else eval_at(z)
            check(y == F(edge["attained"]))
            sign = 1 if side == "high" else -1
            check(0 <= sign * (F(edge["outer"]) - y) <= F(1, 100000))
            # Reconstruct each separating quadratic from three evaluations
            # of the actual weighted sum. Test the vertex and endpoints.
            p = [F(0)] * (2 + len(values) * 2)
            for i, w in edge["weights"]:
                p[i] = F(w)
            pad = F(edge["pad"])
            bound = (
                p[0]
                - p[1]
                + pad
                + sum(p[2 * i + 2] * b - p[2 * i + 3] * a for i, (_, a, b) in enumerate(values))
            )
            check(min(p) >= 0 and bound == sign * F(edge["outer"]))
            last = F(0)
            for segment in edge["segments"]:
                l, r, a, b, c = map(F, segment)
                check(l == last and r > l)
                last = r
                for h in ((l + r) / 2, (l + 2 * r) / 3, r):
                    cost = max(0, h - z)
                    if mode == "average":
                        cost = (h * h - max(0, h - z) ** 2) / (2 * z)
                    check(
                        (a * h + b) * h + c
                        == (p[0] - p[1] + pad) * h
                        - sign * cost
                        + sum(
                            (p[2 * i + 2] - p[2 * i + 3]) * max(0, h - x)
                            for i, (x, _, _) in enumerate(values)
                        )
                    )
                candidates = [l, r]
                if a and l < -b / (2 * a) < r:
                    candidates.append(-b / (2 * a))
                check(min((a * h + b) * h + c for h in candidates) >= 0)
                count += 1
            check(last == max(z, *(x for x, _, _ in values)))
            check(sum(p[::2]) - sum(p[1::2]) + pad - sign == F(edge["constant"]) >= 0)
    return count


def _links(data, values):
    # Differentiate the normalized reference directly, in the spacelike variable.
    z = sp.Symbol("z")
    link = data["probes"]["link"]
    check(link["constant"]["status"] == "EXCLUDED")
    check(link["constant"]["constraints"] == [["3/4", "4221/10000"], ["8/5", "457/2000"]])
    out = {}
    for key, masses in [("second", (1129, 1262)), ("refit", (1088, 1225))]:
        base = link["second"] if key == "second" else link["slope"]["refit"]
        k, l = map(sp.Rational, base["coefficient"])
        ref = sum(
            sp.Rational(w, 1027) * m**2 / (m**2 + 10**6 * z)
            for w, m in zip((546, 481), masses, strict=True)
        )
        y = ref + k * z * ref.diff(z) + l * z**2 * ref.diff(z, 2) / 2
        predictions = [F(y.subs(z, x)) for x, _, _ in values]
        check(all(lo <= v <= hi for (_, lo, hi), v in zip(values, predictions, strict=True)))
        slope = F(-6 * y.diff(z).subs(z, 0)) * F(1973269804, 10**10) ** 2
        inside = F(431, 1000) <= slope <= F(447, 1000)
        check(inside == (key == "refit"))
        if key == "second":
            check(F(base["holdout"][0]["prediction"]) == predictions[-1])
            check(F(link["slope"]["central"]) == slope)
        else:
            check(F(base["slope"]) == slope)
        out[key] = {"prediction": list(map(str, predictions)), "radius_squared": str(slope)}
    cert = link["slope"]["chord"]
    u = sp.Symbol("u")
    lo, hi = map(sp.Rational, cert["inverse_mass_squared"])
    a, b = map(sp.Rational, cert["line"])
    x = sp.Rational(8, 5) * u
    response = (1 - x / (1 + x) * sp.Rational(3, 2) + (x / (1 + x)) ** 2) / (1 + x)
    d, e, f = map(sp.Rational, cert["quotient"])
    check(
        sp.cancel(
            (a - b * u - response) * (1 + x) ** 3 - (u - lo) * (hi - u) * (d * u**2 + e * u + f)
        )
        == 0
    )
    check(min(d, e, f) > 0 and lo > 0)
    upper = 15 * sp.Rational(1973269804, 10**10) ** 2 * (a - sp.Rational(457, 2000)) / b
    check(str(upper) == cert["upper"] and upper < sp.Rational(431, 1000))
    out["upper"] = str(upper)
    return out


def controls(reports):
    values = _readings(reports["pion"])
    return {
        "gravity": _gravity(reports),
        "checked_segments": _curve(values, reports["pion"]["probes"]["curve"]),
        "differentiation": _links(reports["pion"], values),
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
