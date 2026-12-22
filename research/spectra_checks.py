"""Study 020. Independent high-precision checks of force shapes and bounds."""

import argparse
import tomllib
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/spectra"
CASES = ("portal", "split", "mixed", "radii", "drift")
LEMMAS = tuple(
    "Spectra." + s
    for s in (
        "response_eq",
        "rigidity",
        "two_radii",
        "all_radii",
        "tail_bound",
        "four_radii",
        "force_deriv",
    )
)


def experiment(name):
    if name not in CASES:
        raise ValueError(name)
    src = "radii" if name in ("radii", "drift") else "portal"
    data = tomllib.loads((EXAMPLES / f"{src}.toml").read_text())
    spec = data["spectra"]
    if name == "drift":
        spec["design"]["calibration"] = "1/10^5"
    if name in ("split", "mixed"):
        del spec["solve"]
        spec["mass"] = "1 + 4*n*(chi^2-1)/30 + n*s/5"
        if name == "split":
            spec["potential"] = "(chi^2-1)^2/32 + 9*s^2/8"
        else:
            spec.update(
                fields=["chi", "s", "t"],
                vacuum=["1", "0", "0"],
                kinetic=[["1", "0", "0"], ["0", "2", "1"], ["0", "1", "3"]],
                potential="(chi^2-1)^2/4 + (chi^2-1)*s/2 + 3*s^2/2 + s*t + 2*t^2",
            )
    return data


def require(ok):
    if not ok:
        raise ArithmeticError("Не прошёл контроль исследования 020")


def number(x):
    f = F(x.replace("10^6", "1000000").replace("10^5", "100000"))
    return D(f.numerator) / D(f.denominator)


def enclosed(x, values):
    lo, hi = map(number, values)
    require(lo <= x <= hi and hi - lo < D("1e-25"))


def force(m, r):
    return (1 + m * r) * (-m * r).exp()


def verify_design(report):
    spec = report["input"]["spectra"]["design"]
    M = number(report["spectra"][0]["vector_mass"])
    design = report["spectra"][0]["design"]
    radii = list(map(number, spec["radii"]))
    err = dict(zip(radii, map(number, spec["errors"]), strict=True))
    cal = number(spec.get("calibration", "0"))
    low, high = map(number, spec["window"])
    a = radii[0]
    scores = []
    for (b, c), trial in zip(combinations(radii[1:], 2), design["trials"], strict=True):
        require([a, b, c] == list(map(number, trial["radii"])))
        # Equivalent widths from the tangent of the force ratio with respect to mass.
        dx = [(r - a) * (a + r + M * a * r) / ((1 + M * a) * (1 + M * r)) for r in (b, c)]
        u, v = (1 / t for t in dx)
        coeff = [(u - v) / force(M, a), -u / force(M, b), v / force(M, c)]
        for w, pair in zip(coeff, trial["coefficients"], strict=True):
            enclosed(w, pair)
        enclosed(sum(coeff), trial["common"])
        require(
            abs(sum(w * force(M, r) for w, r in zip(coeff, (a, b, c), strict=True))) < D("1e-75")
        )
        bounds = []
        for m, pair in zip((low, high), trial["edge_gaps"], strict=True):
            gap = (
                sum(w * force(m, r) for w, r in zip(coeff, (a, b, c), strict=True))
                * force(M, a)
                / force(m, a)
            )
            require(gap > 0)
            enclosed(gap, pair)
            bounds.append(gap)
        noise = sum(abs(w) * err[r] for w, r in zip(coeff, (a, b, c), strict=True)) + cal * abs(
            sum(coeff)
        )
        enclosed(noise, trial["noise"])
        scores.append(noise / min(bounds))
        enclosed(scores[-1], trial["upper_weight"])
    require(design["contenders"] == [scores.index(min(scores))] == [design["choice"]])
    chosen = design["trials"][design["choice"]]["radii"]
    a, b, c = map(number, chosen)

    # Solve the two linear systems from force values at the selected distances.
    def normalized(m, r):
        return force(m, r) * force(M, a) / (force(M, r) * force(m, a))

    x = (1 - normalized(high, b)) / (normalized(low, b) - normalized(high, b))
    y = 1 - x
    require(min(x, y) > 0)
    mimic = design["two_radii"]
    enclosed(x, mimic["weights"][0])
    enclosed(y, mimic["weights"][1])
    enclosed(x * normalized(low, c) + y * normalized(high, c) - 1, mimic["third_normalized"])

    def delta(m, t):
        return force(m, t) - force(m, a)

    # Use the first radius as a reference in both rows.
    x = (delta(M, c) - delta(M, b) * delta(high, c) / delta(high, b)) / (
        delta(low, c) - delta(low, b) * delta(high, c) / delta(high, b)
    )
    y = (delta(M, b) - x * delta(low, b)) / delta(high, b)
    require(min(x, y) > 0)
    shift = force(M, a) - x * force(low, a) - y * force(high, a)
    alt = design["free_offset_control"]
    enclosed(shift, alt["offset"])
    for val, interval in zip((x, y), alt["residues"], strict=True):
        enclosed(val, interval)
    for r in radii:
        excess = x * force(low, r) + y * force(high, r) - force(M, r) + shift
        if r in (a, b, c):
            require(abs(excess) < D("1e-75"))
        else:
            require(abs(excess) > D("1e-7"))
            key = next(k for k in alt["other_radii"] if number(k) == r)
            enclosed(excess, alt["other_radii"][key])
    return {"checked": len(scores), "best": chosen, "limit": str(+min(scores))}


def mixed_roots():
    # det(H-xK) from the tridiagonal physical matrices.
    def det(x):
        return (2 - x) * ((3 - 2 * x) * (4 - 3 * x) - (1 - x) ** 2) - (4 - 3 * x)

    result = []
    for step in range(40):
        lo, hi = D(step) / 10, D(step + 1) / 10
        if det(lo) == 0:
            hi = lo
        elif det(lo) * det(hi) >= 0:
            continue
        for _ in range(240):
            mid = (lo + hi) / 2
            if det(mid) * det(lo) > 0:
                lo = mid
            else:
                hi = mid
        x = (lo + hi) / 2
        # Construct and normalize each eigenvector in the kinetic metric.
        s = x - 2
        t = -(1 - x) * s / (4 - 3 * x)
        norm = 1 + 2 * s * s + 2 * s * t + 3 * t * t
        result.append((x.sqrt(), (D(4) / 15 + s / 5) ** 2 / norm))
    require(len(result) == 3)
    return result


def controls(runs):
    with localcontext() as ctx:
        ctx.prec = 90
        checks = {name: verify_design(run) for name, run in runs.items()}
        require(checks["portal"]["best"] == ["1", "2", "4"])
        require(checks["radii"]["best"] == ["1", "3/2", "4"])
        require(checks["drift"]["best"] == ["1", "3/2", "3"])
        portal = runs["portal"]["spectra"][0]["action"]
        require(portal["status"] == "COMPLETE" and len(portal["solutions"]) == 2)
        for s in portal["solutions"]:
            require(s["matched"] and s["spectrum"][1]["invisible"])
        for name, terms in [
            ("split", [(D("0.5"), D(16) / 225), (D("1.5"), D(1) / 25)]),
            ("mixed", mixed_roots()),
        ]:
            report = runs[name]
            (sol,) = report["spectra"][0]["action"]["solutions"]
            require(not sol["matched"])
            for body, pair in sol["self_pairs"].items():
                n = number(report["bodies"][body][1])
                for t, interval in pair["excess"].items():
                    r = number(t)
                    expected = n * n * (sum(w * force(m, r) for m, w in terms) - force(D(1), r) / 9)
                    enclosed(expected, interval)
        return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    runs = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        runs[name] = run.report
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        source = run.certificate()
        require(exchange.replay(path).certificate() == source)
        if args.verify:
            verify(source, theorem=THEOREM)
        write_file(args.output / f"{name}.lean", source)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(runs)))
    if args.verify:
        verify((EXAMPLES / "Three.lean").read_text(), theorem="Spectra.fifty_six", also=LEMMAS)
        verify(
            (EXAMPLES / "Inverse.lean").read_text(),
            theorem="Portal.classify",
            also=("Portal.regular",),
        )
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
