"""Study 019. Reconstruct the finite windows with rational arithmetic alone."""

import argparse
import tomllib
from fractions import Fraction as F
from itertools import pairwise
from math import isqrt
from pathlib import Path

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from research.mediators_checks import reading

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/currents"
CASES = (
    "zero",
    "one",
    "two",
    "singlets",
    "independent",
    "flavors",
    "binding",
    "earth",
    "no_alpha",
    "extended",
)
LEMMAS = tuple(
    "Currents." + s for s in ("neutral", "two", "family", "threshold", "eliminate", "matching")
)


def experiment(name):
    if name not in CASES:
        raise ValueError(name)
    source = "binding" if name in ("earth", "no_alpha", "extended") else name
    if name in ("zero", "one", "two", "independent"):
        source = "singlets"
    data = tomllib.loads((EXAMPLES / f"{source}.toml").read_text())
    if name in ("zero", "one", "two", "independent"):
        current = data["currents"]
        del current["operators"], current["insertions"], current["degree"]
        fields = current["fermions"]
        fields["a"]["copies"] = 1
        if name in ("zero", "one"):
            del fields["b"]
        if name == "zero":
            del fields["a"]
        if name == "independent":
            fields["c"] = dict(fields["b"])
    if name == "earth":
        del data["observations"]["be_al"]
    if name == "no_alpha":
        del data["observations"]["alpha_g"]
    if name == "extended":
        data["scalar"] = {"fields": ["phi", "chi"], "mass": "1+phi*(n+coulomb)+chi*coulomb"}
    return data


def require(test):
    if not test:
        raise ArithmeticError("Не прошёл контроль исследования 019")


def coefficients(report):
    # Start at compiled material compositions. Re-evaluate accelerations
    # independently of the response matrices at three interpolation nodes.
    data = dict(report["input"])
    data["composition"] = {
        k: dict(zip(data["channels"], v, strict=True)) for k, v in report["bodies"].items()
    }
    for item in data["observations"].values():
        v = reading(data, item, {}, "vector", (0, 1, 0))
        plus, mid, minus = [reading(data, item, {}, "scalar", (0, 1, k)) for k in (1, 0, -1)]
        for i in range(2):
            yield (
                ((plus[i] + minus[i]) / 2 - mid[i], (plus[i] - minus[i]) / 2, mid[i]),
                v[i],
                v[i + 2],
            )


def roots(p):
    """Exact rational roots or disjoint rational enclosures of quadratic surds."""
    a, b, c = p
    if not a:
        return [(-c / b, -c / b)] if b else []
    # Monic normalization ensures a common irrational root has one representation.
    u, d = -b / (2 * a), (b / (2 * a)) ** 2 - c / a
    if d < 0:
        return []
    if not d:
        return [(u, u)]
    exact = F(isqrt(d.numerator), isqrt(d.denominator))
    if exact**2 == d:
        return [(u - exact, u - exact), (u + exact, u + exact)]
    scale = 10**60
    low = F(isqrt(d.numerator * scale**2 // d.denominator), scale)
    high = low + F(1, scale)
    return [(u - high, u - low), (u + low, u + high)]


def evaluate(poly, k):
    a, b, c = poly
    return (a * k + b) * k + c


def acceptable(rows, k):
    # t = S / (S+V). Each observation cuts an interval in [0,1].
    lo, hi = F(0), F(1)
    for p, b in rows:
        m = evaluate(p, k) - b
        if m > 0:
            hi = min(hi, -b / m)
        elif m < 0:
            lo = max(lo, -b / m)
        elif b > 0:
            return False
    return lo <= hi


def verify_window(rows, level, window):
    inv = F(0) if level == "unbounded" else 1 / F(level)
    rows = [((a, b, c - d * inv), v - d * inv) for (a, b, c), v, d in rows]
    # Candidate changes of feasibility occur at an endpoint in t or at
    # coincident cuts. Include changes of slope, even for redundant rows.
    polynomials = [p for p, _ in rows]
    polynomials.extend((a, b, c - v) for (a, b, c), v in rows)
    for i, (p, v) in enumerate(rows):
        for q, w in rows[:i]:
            polynomials.append(tuple(v * y - w * x for x, y in zip(p, q, strict=True)))
    points = sorted({z for p in polynomials for z in roots(p)})
    require(all(p[1] < q[0] for p, q in pairwise(points)))

    def endpoint(obj):
        if obj is None:
            return None
        a, b = map(F, obj["isolate"])
        v = list(map(F, window["tests"][obj["polynomial"]]["coefficients"]))
        found = [z for z in roots([F(0)] * (3 - len(v)) + v) if a <= z[0] <= z[1] <= b]
        require(len(found) == 1 and found[0] in points)
        return found[0]

    intervals = [(endpoint(c["lower"]), endpoint(c["upper"])) for c in window["intervals"]]
    require(all(a is None or b is None or a <= b for a, b in intervals))
    require(all(left[1] and right[0] and left[1] < right[0] for left, right in pairwise(intervals)))

    # An irrational isolated point would require a separate algebraic test.
    # In these runs, all irrational boundary points have a feasible side
    # or an explicit strict contradiction that persists up to the point.
    def inside(k):
        return any((a is None or a[0] <= k) and (b is None or k <= b[1]) for a, b in intervals)

    probes = [(p[1] + q[0]) / 2 for p, q in pairwise(points)]
    if points:
        probes.extend([points[0][0] - 1, points[-1][1] + 1])
    else:
        probes.append(F(0))
    for z in points:
        if z[0] == z[1]:
            probes.append(z[0])
        else:
            # Evaluate exactly in Q[x]/(minimal polynomial), by testing
            # zeros via the root list and taking signs at the enclosure.
            def sign(p, z=z):
                return 0 if z in roots(p) else evaluate(p, z[0])

            # The lower envelope over t is feasible iff every positive
            # linear combination with zero slope has nonpositive offset.
            signs = [sign((a, b, c - v)) for (a, b, c), v in rows]
            feasible = all(m != 0 or v <= 0 for m, (_, v) in zip(signs, rows, strict=True))
            for i, (p, v) in enumerate(rows):
                if signs[i] < 0:
                    feasible &= sign(p) <= 0
                if signs[i] > 0:
                    feasible &= v <= 0
                    for j, (q, w) in enumerate(rows):
                        if signs[j] < 0:
                            feasible &= (
                                sign(tuple(w * x - v * y for x, y in zip(p, q, strict=True))) <= 0
                            )
            require(inside(z[0]) == feasible)
    require(all(acceptable(rows, k) == inside(k) for k in probes))
    return {"open_cells": len(probes) - sum(a == b for a, b in points), "points": len(points)}


def controls(runs):
    for name, r in runs.items():
        current = r["currents"]
        require(current["projection_status"] == "COMPLETE")
        require(current["status"] == ("PARAMETRIZED" if name == "independent" else "COMPLETE"))
    for name in ("zero", "one", "two"):
        require(not runs[name]["images"][0]["vector_map"])
    require(len(runs["singlets"]["currents"]["branches"]) == 2)
    require(len(runs["flavors"]["currents"]["branches"]) == 3)
    summary = {}
    for name in ("binding", "earth", "no_alpha"):
        report = runs[name]
        image = report["images"][0]
        require(image["vector_map"] == [["0", "1", "0"]])
        rows = list(coefficients(report))
        summary[name] = {
            key: verify_window(rows, key, window) for key, window in image["windows"].items()
        }
        for sample in image["samples"]:
            k = F(sample["parameter"])
            result = sample["mediators"]
            if k == 0:
                require(result["status"] == "UNBOUNDED")
            else:
                require(result["status"] == "BOUNDED" and result["lower"] == result["upper"])
                bound = F(result["upper"])
                for t, expected in [(bound, True), (bound + F(1, 10**30), False)]:
                    require(
                        acceptable([((a, b, c - d / t), v - d / t) for (a, b, c), v, d in rows], k)
                        == expected
                    )
        n, c = map(F, report["bodies"]["Earth"][1:])
        window = image["windows"]["unbounded"]
        expected = [-n / c, F(0)] if name == "earth" else [F(0)]
        require(len(window["intervals"]) == len(expected))
        for point, k in zip(window["intervals"], expected, strict=True):
            require(point["lower"] == point["upper"] and point["lower"]["isolate"] == [str(k)] * 2)
        if name != "earth":
            require(window["singleton_proof"]["value"] == "0")
    require(runs["extended"]["images"][0]["samples"][0]["mediators"]["status"] == "UNBOUNDED")
    return {"independent_checks": summary, "earth_blind": str(-n / c)}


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
        print(name, run.report["currents"]["status"], flush=True)
    write_file(args.output / "controls.json", encode(controls(runs)))
    if args.verify:
        verify(
            (EXAMPLES / "Classification.lean").read_text(), theorem="Currents.paired", also=LEMMAS
        )
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
