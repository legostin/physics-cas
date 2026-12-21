"""Study 013. Independent polygon clipping, projection checks and ODE controls."""

import argparse
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from sympy import Rational as Q

from physics_cas import measure
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.measure_lean import THEOREM
from research.joint_checks import synthetic
from research.measure_checks import require

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/families"

# DESI DR2 II Table IV, z_eff, D_H/r_d and its uncertainty, all in thousandths.
DISTANCES = {
    "lrg1": (510, 21863, 425),
    "lrg2": (706, 19455, 330),
    "lrg_elg": (934, 17641, 193),
    "elg2": (1321, 14176, 221),
    "qso": (1484, 12817, 516),
    "lya": (2330, 8632, 101),
}
POWERS = {"constant": 0, "inverse": -1, "linear": 1}


def strip(record, factor):
    z, mean, sigma = record
    lo, hi = (F(100000, mean + sign * factor * sigma) ** 2 for sign in (1, -1))
    return 1 + F(z, 1000), lo, hi


def edges(poly):
    return zip(poly, poly[1:] + poly[:1], strict=True)


def clip(poly, offset):
    """Clip a cyclically ordered polygon to offset >= 0."""
    out = []
    for p, q in edges(poly):
        a, b = offset(*p), offset(*q)
        if a >= 0:
            out.append(p)
        if a * b < 0:
            out.append(tuple((a * y - b * x) / (a - b) for x, y in zip(p, q, strict=True)))
    return out


def polygon(n, factor=2, cap=40):
    poly = [(0, 0), (cap, 0), (cap, cap), (0, cap)]
    for r in DISTANCES.values():
        z, lo, hi = strip(r, factor)
        poly = clip(poly, lambda a, b, z=z, lo=lo: a * z**3 + b * z**n - lo)
        poly = clip(poly, lambda a, b, z=z, hi=hi: hi - a * z**3 - b * z**n)
    return poly


def normals(rows):
    if len(rows[0]) == 2:
        for x, y in rows:
            yield -y, x
    else:
        for (a, b, c), (x, y, z) in combinations(rows, 2):
            yield b * z - c * y, c * x - a * z, a * y - b * x


def scalar(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def threshold(a, b, tol):
    """Largest separating scale by facet normals of a Minkowski difference.

    An edge of either projected polygon, or a coordinate segment from the
    error box, gives an edge direction. In k dimensions each facet has k-1
    independent edge directions. Both orientations are tested.
    """
    k = len(tol)
    rows = [tuple(int(i == j) for i in range(k)) for j in range(k)]
    for poly in (a, b):
        rows.extend(tuple(x - y for x, y in zip(p, q, strict=True)) for p, q in edges(poly))
    best = F(0)
    for w in normals(rows):
        if any(w):
            left, right = ([scalar(w, v) for v in pts] for pts in (a, b))
            best = max(
                best,
                max(min(left) - max(right), min(right) - max(left))
                / (2 * scalar(map(abs, w), tol)),
            )
    return best


def geometry(run):
    menu = sorted(run.probes.keys() - run.observed.keys(), key=lambda k: run.probes[k].at)
    xs = {k: 1 + F(run.probes[k].at) for k in menu}
    es = {k: F(round(10 + F(17, 5) * x**3), 100) for k, x in xs.items()}
    require(all(e == run.probes[k].error for k, e in es.items()), "future errors")
    for k, row in DISTANCES.items():
        x, lo, hi = strip(row, 2)
        p = run.probes[k]
        require((1 + p.at, run.observed[k] - p.error, run.observed[k] + p.error) == (x, lo, hi), k)
    polys = {k: polygon(n) for k, n in POWERS.items()}
    for k, poly in polys.items():
        require(poly and set(poly) == set(polygon(POWERS[k], cap=400)), k)
        for i, j in enumerate(("a", "b")):
            vals = [p[i] for p in poly]
            bounds = [[str(min(vals)), str(max(vals))]]
            require(run.report["families"][k]["projections"][j]["inner"] == bounds, k)
    results = {}
    for size in (2, 3):
        for subset in combinations(menu, size):
            spectra = {
                k: [tuple(a * xs[j] ** 3 + b * xs[j] ** POWERS[k] for j in subset) for a, b in poly]
                for k, poly in polys.items()
            }
            thresholds = {
                (i, j): threshold(spectra[i], spectra[j], tuple(es[k] for k in subset))
                for i, j in combinations(POWERS, 2)
            }
            results[subset] = min(thresholds.values())
            if set(subset) == set(run.report["plan"]["probes"]):
                for pair in run.report["pairs"]:
                    actual = thresholds[tuple(pair["models"])]
                    require(
                        F(pair["separates_below"])
                        <= actual
                        == F(pair["overlap_from"]["error_scale"]),
                        subset,
                    )
    require(all(q <= 1 for s, q in results.items() if len(s) == 2), "found cheaper plan")
    return {" ".join(s): str(v) for s, v in results.items()}


def sensitivity(factor):
    d = measure.load(EXAMPLES / "bao.toml")
    for key, (_, mean, sigma) in DISTANCES.items():
        low, high = (f"(100000/{mean + sign * factor * sigma})^2" for sign in (1, -1))
        d["observed"][key] = f"({low}+{high})/2"
        d["probes"][key]["error"] = f"({high}-{low})/2"
    run = measure.experiment(d)
    r = run.report
    require(r["survivors"] == [k for k, n in POWERS.items() if polygon(n, factor)], factor)
    return run


def radial_witnesses(run):
    """A second integration of the actual profiles with fixed parameters and finer steps."""
    from sympy import Symbol

    from physics_cas.measure_models import radial
    from physics_cas.validated import Interval, integrate

    d = run.report["input"]
    pair = run.report["pairs"][0]
    count = 0
    for case in [*run.report["counterexamples"], pair["overlap_from"]]:
        for name, pt in zip(pair["models"], case["points"], strict=True):
            k, u = map(Q, pt["values"])
            param = Symbol("a" if name == "exponential" else "b")
            scene = d["scenes"]["exterior"] | {"slope": "0"}
            system, r, state = radial(4, {"flow": d["models"][name]["flow"]}, scene, param)
            fixed = (state[0], Interval.point(u), *state[2:], Interval.point(k))
            read = run.observed | {k: Q(y) for k, y in case["readings"].items()}
            values, _ = integrate(
                system, r, fixed, [run.probes[k].at for k in read], step=Q(1, 40), order=11
            )
            for key, y in read.items():
                p = run.probes[key]
                tol = p.error if key in run.observed else p.error * Q(case.get("error_scale", "1"))
                lo, hi = values[p.at][p.channel].rational()
                require(y - tol <= lo <= hi <= y + tol, (name, key))
            count += 1
    return count


def study(directory, verify_lean):
    def save(name, run):
        r = run.report
        print(name, r["status"], r["plan"], flush=True)
        write_file(directory / (name + ".json"), encode(r))
        if r["status"] in ("PLANNED", "OVERLAP"):
            source = run.certificate()
            if verify_lean:
                verify(source, theorem=THEOREM)
                print("LEAN_VERIFIED", name, flush=True)
            write_file(directory / (name + ".lean"), source)

    def case(name):
        run = measure.experiment(measure.load(EXAMPLES / (name + ".toml")))
        save(name, run)
        return run

    lines = case("lines")
    require(lines.report["plan"] == {"probes": ["early", "late"], "cost": 2}, "intercept")
    islands = case("islands")
    require(len(islands.report["pairs"][0]["rules"]) == 2, "convexification")

    run = case("bao")
    scales = geometry(run)
    ordered = sorted(((F(v), k) for k, v in scales.items()), reverse=True)
    require(sum(v > 1 for v, k in ordered) == 3, "number of usable triples")
    plan = run.report["plan"]
    robust = run.report["robustness"]
    require(set(ordered[0][1].split()) == set(plan["probes"]), "winner")
    require(
        ordered[1][0]
        == F(robust["other_plans_overlap_from"])
        < F(robust["unique_at"])
        < F(robust["separates_below"])
        <= ordered[0][0],
        "thresholds",
    )
    one = sensitivity(1)
    three = sensitivity(3)
    require(
        one.report["status"] == "RETAINED" and three.report["status"] == "OVERLAP", "sensitivity"
    )
    save("wide", three)

    field = case("couplings")
    d = field.report["input"]
    require(
        field.report["optimal_cost"] and field.report["plan"]["probes"] == ["first", "second"],
        "electric probes",
    )
    checks = {
        "thresholds": scales,
        "narrow_survivors": one.report["survivors"],
        "ode_witnesses": radial_witnesses(field),
        "follow_up": {},
    }
    for name in ("exponential", "linear"):
        truth = synthetic(d, name == "linear")
        for k, x in field.observed.items():
            require(abs(Q(truth[k]) - x) + Q(1, 2000000) <= field.probes[k].error, k)
        readings = {k: truth[k] for k in field.report["plan"]["probes"]}
        after = measure.experiment(
            measure.with_readings(d, [f"{k}={v}" for k, v in readings.items()])
        )
        save(name, after)
        r = after.report
        require(r["status"] == "RETAINED" and r["survivors"] == [name], name)
        bounds = r["families"][name]["predictions"]["geometry"]
        require(any(Q(a) <= Q(truth["geometry"]) <= Q(b) for a, b in bounds), "geometry")
        checks["follow_up"][name] = {
            "readings": readings,
            "held_out": truth["geometry"],
            "predicted": bounds,
        }
    write_file(directory / "controls.json", encode(checks))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    study(args.directory, args.verify)
