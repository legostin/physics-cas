"""Independent subset enumeration and direct potential on the transported fields."""

from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from random import Random

from physics_cas import rescale
from physics_cas.casimir_shells import check

from .barrier_precision import REF, D, R, mp, potential
from .flux_audit import rad, real


def clear(row):
    a = list(map(Q, row[3:] + [row[2]]))
    c = lcm(*(x.denominator for x in a))
    return tuple(int(c * x) for x in a)


def consistent(matrix):
    # Pivot backwards, cross multiplying without any rational division.
    basis = {}
    for v in matrix:
        while True:
            j = next((j for j in reversed(range(len(v) - 1)) if v[j]), None)
            if j is None:
                if v[-1]:
                    return False
                break
            if j not in basis:
                basis[j] = v
                break
            u = basis[j]
            v = tuple(u[j] * x - v[j] * y for x, y in zip(v, u, strict=True))
    return True


def brute(report):
    r = report["result"]
    rows = report["program"]["equations"]
    matrix = list(map(clear, rows))
    pay = [i for i, row in enumerate(rows) if row[1]]
    alternatives = []
    for size in range(len(pay) + 1):
        for deleted in combinations(pay, size):
            keep = [v for i, v in enumerate(matrix) if i not in deleted]
            if consistent(keep):
                alternatives.append((sum(rows[i][1] for i in deleted), deleted))
    best = min((c for c, _ in alternatives), default=None)
    expected = {v for c, v in alternatives if c == best}
    check(best == r["cost"] and expected == {tuple(z["omitted"]) for z in r["families"]})
    # Minimal masks strictly containing an optimum are not competitors.
    rival = min(
        (c for c, v in alternatives if not any(set(t) <= set(v) for t in expected)), default=None
    )
    margin = report["stability"]
    if expected and best > 0:
        base = set(min(expected))
        radii = []
        for value, mask in alternatives:
            if base <= set(mask):
                continue
            changed = sum(rows[j][1] for j in base ^ set(mask))
            radii.append(Q(value - best, changed))
        if radii:
            check(margin["radius"] == str(min(radii)))
        else:
            check(margin["status"] == "forced")
    return {
        "radius": margin.get("radius"),
        "subsets": 2 ** len(pay),
        "optimal_masks": len(expected),
        "cost": best,
        "different_support": rival,
    }


def random_examples(count):
    gen = Random(94127)
    stats = {"exact": 0, "broken": 0, "impossible": 0, "subsets": 0, "ties": 0}
    for _ in range(count):
        n = gen.randint(1, 4)
        rows = []
        for i in range(gen.randint(1, 8)):
            values = [str(Q(gen.randint(-2, 2), gen.randint(1, 4))) for _ in range(n + 1)]
            rows.append([f"row{i}", gen.choice((0, 0, 1, 2, 2, 3)), *values])
        case = {
            "mode": "fit",
            "axes": [f"z{i}" for i in range(n)],
            "equations": rows,
            "readings": [],
        }
        result = rescale.study(case)
        rescale.audit(result)
        info = brute(result)
        stats[result["status"]] += 1
        stats["subsets"] += info["subsets"]
        stats["ties"] += info["optimal_masks"] > 1
    return stats


def direct(z):
    """Re-evaluate the winding sum at the final lengths in a separate implementation."""
    row = z["row"]
    r = R(z["input"]["factor"])
    t = mp.root(r, 3)
    c = list(map(real, row["center"]))
    moved = [c[0] / t**8, *[u / t**2 for u in c[1:7]]]
    x = [mp.log(k / a) for k, a in zip(moved, REF, strict=True)] + [c[7], r * c[8], c[9]]
    unit = D * 8 * (2 * mp.pi) ** 8 * R("1e36") / mp.fprod(REF)
    f, df = potential(x, 0, 0, z["destination"]["flux"], order=112)
    value = f * unit
    check(real(z["energy"][0]) < value < real(z["energy"][1]))
    check(max(map(abs, df)) > 1)
    return {
        "energy_at_moved_center": mp.nstr(value, 20),
        "max_gradient_component_in_reference_units": mp.nstr(max(map(abs, df)), 10),
        "starts": rad(row),
    }


def audit(results):
    for z in results.values():
        rescale.audit(z)
    scans = {key: brute(z) for key, z in results.items() if z["input"]["mode"] != "trial"}
    return {
        "exhaustive": scans,
        "random": random_examples(1200),
        "endpoint_check": {k: direct(results[k]) for k in ("jump", "control")},
        "digits": mp.dps,
        "nodes_per_half": 112,
        "scope": "independent numerics at centres only, not a second interval proof",
    }
