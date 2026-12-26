"""Independent verification from exact Eotvos definitions and 3D vertex enumeration."""

from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from .levels_inputs import H85, H87, M85, M87


def require(ok):
    if not ok:
        raise ArithmeticError("Независимая проверка 068 не прошла")


def eta(x, y):
    return 2 * 10**10 * (x - y) / (x + y)


def algebra(result):
    inp = result["input"]
    edges = []
    for rec in inp["observations"].values():
        edges.append((*rec["eta"], *map(Q, rec["band"])))
    for k, band in inp.get("opened", {}).items():
        if k != "clock":
            edges.append((*inp["targets"][k]["eta"], *map(Q, band)))
    # Use the measured acceleration of the lower 87Rb state as the unit.
    a, b, d = sp.symbols("a b d")
    states = {"a": a, "b": b, "c": sp.Integer(1), "d": d}
    planes = []
    for u, v, lo, hi in edges:
        for y in (lo, hi):
            planes.append((2 * 10**10 - y) * states[u] - (2 * 10**10 + y) * states[v])
    same = "clock" in inp.get("opened", {})
    if same:
        planes.append((b - a) * (M85 + H85) / H85 + a - (d - 1) * (M87 + H87) / H87 - 1)
    mat, vec = sp.linear_eq_to_matrix(planes, [a, b, d])
    vertices = set()
    for ix in combinations(range(len(planes)), 3):
        block = mat[list(ix), :]
        if block.det():
            x, y, z = map(Q, block.inv() * vec[list(ix), :])
            st = {"a": x, "b": y, "c": Q(1), "d": z}
            if min(st.values()) <= 0 or not all(
                lo <= eta(st[u], st[v]) <= hi for u, v, lo, hi in edges
            ):
                continue
            pred = (y - x) * (M85 + H85) / H85 + x - (z - 1) * (M87 + H87) / H87 - 1
            if not same or pred == 0:
                vertices.add((x, y, z, pred))
    require(vertices)
    extrema = {}
    results = result.get("after", result["initial"])["targets"]
    for key in results:
        readings = []
        for x, y, z, pred in sorted(vertices):
            readings.append(
                {"hf85": eta(x, y), "hf87": eta(Q(1), z), "upper": eta(y, z), "clock": pred}[key]
            )
        ends = [min(readings), max(readings)]
        iv = results[key]["interval"]
        require(iv["closed"] == [True, True] and list(map(Q, iv["ends"])) == ends)
        extrema[key] = list(map(str, ends))
    return {"vertices": len(vertices), "ranges": extrema}


def threshold(report):
    # On the first contact the large r1,r4 must be lowered and the other
    # two raised. Compare the two implied ratios c / d exactly.
    def residual(t):
        def ratio(v):
            m = 2 * 10**10
            return (m + v) / (m - v)

        a, b, c, d = [
            ratio((x + s * y * t) / 10)
            for x, y, s in [(15, 32, -1), (-6, 37, 1), (-25, 41, 1), (-27, 36, -1)]
        ]
        return a * d - b * c

    bounds = report["initial"]["tolerance"]
    lo, hi = map(Q, (bounds["excluded"], bounds["feasible"]))
    require(residual(lo) > 0 >= residual(hi))
    return {"positive": str(residual(lo)), "nonpositive": str(residual(hi))}


def controls(results):
    checks = {
        k: algebra(results[k]) for k in ("rubidium", "bragg", "combined", "equality", "wideBoth")
    }
    bound = results["combined"]["after"]["tolerance"]
    single = Q(27, 10) / (Q(36, 10) + Q(12, 100))
    require(Q(bound["excluded"]) < single <= Q(bound["feasible"]))
    t = -Q(12, 100) * single
    y = (2 * 10**10 + t) / (2 * 10**10 - t)
    require(eta(y, Q(1)) == t)
    for r, x, w in [
        (0, 15, 32),
        (0, -6, 37),
        (t, -25, 41),
        (t, -27, 36),
        (0, 9, 27),
        (t, 0, Q(6, 5)),
    ]:
        require(abs(10 * r - x) <= w * single)
    return {
        "vertices": checks,
        "threshold": threshold(results["rubidium"]),
        "duplicate_floor": str(single),
    }
