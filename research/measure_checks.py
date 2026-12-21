"""Independent controls for the synthetic experiments of study 011."""

import argparse
import json
from itertools import combinations
from math import factorial
from pathlib import Path

from sympy import Rational as Q

from physics_cas.bands import Band, Region
from physics_cas.lab import encode, write_file
from physics_cas.measure import experiment, load
from physics_cas.measure_models import radial
from physics_cas.validated import integrate

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def require(test, case):
    if not test:
        raise ArithmeticError(case)


def exterior(y):
    # Closed form in the auxiliary radius rho. No Taylor data or ODE calls.
    rho = 7 / (1 - y**3)
    A = (1 - Q(189, 25) / rho) * y
    H = (1 + 2 * y**3) / (3 * y**2)
    E = Q(42, 5) / rho**2
    return y * rho, {"norm": A * H**2, "clock": A * 400 / 11, "electric": E, "field2": -2 * E**2}


def exact_solution(after):
    data = after["input"]
    model = json.loads((EXAMPLES / "radial/dilaton.json").read_text())["models"][
        "branch1_exponential_1"
    ]
    setup = radial(4, model, data["scenes"]["exterior"])
    targets = dict(exterior(Q(p, 100)) for p in (49, 50, 51, 52))
    values, _ = integrate(*setup, targets, step=Q(data["step"]), order=data["order"])
    for r, channels in targets.items():
        for name, truth in channels.items():
            lo, hi = values[r][name].rational()
            require(lo <= truth <= hi, (r, name, truth))
    for k, y in data["observed"].items():
        p = data["probes"][k]
        exact = targets[Q(p["at"])][p["channel"]]
        require(abs(exact - Q(y)) <= Q(p["error"]), (k, y, exact))
    return {str(r): {k: str(x) for k, x in channels.items()} for r, channels in targets.items()}


def dimension():
    d = EXAMPLES / "radial"
    flow = json.loads((d / "rate.json").read_text())["models"]["branch1_log_rate_1"]
    data = load(d / "five.toml")
    radius = Q(21, 10)

    def run(model):
        setup = radial(5, model, data["scenes"]["electric"])
        values, _ = integrate(*setup, [radius], step=Q(1, 80), order=12)
        return values[radius]

    action = run({"action": {"curvature": "1-3*phi^2"}})
    reconstructed = run(flow)
    tuned = run(data["models"]["tuned"])
    for key, value in action.items():
        value.intersect(reconstructed[key])
    a, b = action["norm"], tuned["norm"]
    require(a.lo > b.hi or a.hi < b.lo, "tuned model not resolved")
    return {
        "radius": str(radius),
        "overlapping_channels": sorted(action),
        "norm": {
            k: list(map(str, v["norm"].rational()))
            for k, v in (("action", action), ("flow", reconstructed), ("tuned", tuned))
        },
    }


def oscillator(report):
    # Bound cos(x) by successive alternating sums on [0,1].
    def cosine(x):
        upper = sum((-1) ** i * x ** (2 * i) / factorial(2 * i) for i in range(9))
        return (upper - x**18 / factorial(18)) * Q(999, 1000), upper * Q(1001, 1000)

    count = 0
    for name, model in report["input"]["models"].items():
        x, y = (cosine({"1": Q(1, 2), "4": Q(1)}[model["parameters"][k]]) for k in ("a", "b"))
        combined = tuple(i + 2 * j for i, j in zip(x, y, strict=True))
        for key, (low, high) in (("left", x), ("right", y), ("combined", combined)):
            lo, hi = map(Q, report["predictions"][name][key])
            require(lo <= low <= high <= hi, (name, key))
            count += 1
    return count


def menus(report):
    """Enumerate all menus. Eliminate the two offsets and every reading by exact LP."""
    data = report["input"]
    probes = data["probes"]
    bias = data.get("bias", {})
    seen = data.get("observed", {})
    names = sorted(probes.keys() - seen.keys())
    pairs = list(combinations(report["survivors"], 2))

    def possible(pair, selected, inner):
        # Independent variables for each offset in each world and for each common reading.
        keys = [(i, g) for i in pair for g in bias] + list(selected)

        def row(u, v=None):
            return tuple(int(k == u) - int(k == v) for k in keys)

        bands = [Band(row((i, g)), -Q(b), Q(b)) for i in pair for g, b in bias.items()]
        for i in pair:
            for k in (*selected, *seen):
                spec = probes[k]
                e = Q(spec["error"])
                lo, hi = map(Q, report["predictions"][i][k])
                if inner:
                    lo, hi = hi, lo
                if lo - e > hi + e:
                    return False
                y = Q(seen.get(k, "0"))
                bands.append(Band(row(k, (i, spec.get("instrument"))), lo - e - y, hi + e - y))
        return Region(len(keys), bands).point is not None

    best = []
    for inner in (False, True):
        candidates = []
        for r in range(len(names) + 1):
            for subset in combinations(names, r):
                if all(not possible(pair, subset, inner) for pair in pairs):
                    candidates.append(sum(probes[k].get("cost", 1) for k in subset))
        best.append(min(candidates, default=None))
    require(best[0] == best[1] == (report["plan"] or {}).get("cost"), best)
    require(report["cost_floor"] == best[1], best)
    return {"subsets": 2 ** len(names), "minimum_cost": best[0]}


def check_scan(report):
    """Compare the sweep to the quadratic definition on every pair of rectangles."""
    data = report["input"]
    cells = report["cells"]
    edges = [data["scan"]["interval"][0], *(c["interval"][1] for c in cells)]
    require(edges[-1] == data["scan"]["interval"][1], "domain")
    for i, c in enumerate(cells):
        require(c["interval"] == edges[i : i + 2] and Q(edges[i]) < Q(edges[i + 1]), "gap")
    require(any(Q(a) <= 1 <= Q(b) for a, b in report["inner"]), "lost a=1")
    results = {}
    for k, bounds in report["recommendation"]["bounds"].items():
        e = Q(data["probes"][k]["error"])
        results[k] = {}
        for side in ("lower", "upper"):
            rows = []
            for c in cells:
                if c["status"] == "OUT" or (side == "lower" and c["status"] != "IN"):
                    continue
                a, b = map(Q, c["interval"])
                l, h = map(Q, c["predictions"][k])
                if side == "lower":
                    l, h = h, l
                if l - e <= h + e:
                    rows.append((a, b, l - e, h + e))
            width = max(
                (b - a for a, _, l, h in rows for _, b, u, v in rows if l <= v and u <= h),
                default=0,
            )
            require(width == Q(bounds[side]), (k, side, width))
            results[k][side] = str(width)
    return results


def sensitivity():
    """Change just one future error budget. No additional observation is supplied."""
    data = load(EXAMPLES / "measure/coupling.toml")
    error = "1/1000"
    data["probes"]["electric"]["error"] = error
    report = experiment(data).report
    info = report["recommendation"]
    require(info["minimax_certified"] and info["next"] == "geometry", "sensor choice")
    return {"electric_error": error, "next": info["next"], "bounds": check_scan(report)}


def check(directory):
    def read(k):
        return json.loads((directory / (k + ".json")).read_text())

    result = {
        "exact_exterior": exact_solution(read("after")),
        "dimension_five": dimension(),
        "oscillator_bounds": oscillator(read("modes")),
        "exhaustive": {k: menus(read(k)) for k in ("exchange", "first", "drift", "modes")},
        "quadratic_diameters": {k: check_scan(read(k)) for k in ("coupling", "after")},
        "sensitivity": sensitivity(),
    }
    write_file(directory / "controls.json", encode(result))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    check(parser.parse_args().directory)
