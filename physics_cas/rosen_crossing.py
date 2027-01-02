"""Certify uniqueness when two adjacent gaps cross at the global optimum."""

from fractions import Fraction as Q

from .rosen_plan import Cell, diff, evaluate
from .scale_laws import bernstein


def derivative(row):
    return tuple(i * y for i, y in enumerate(row) if i) or (Q(0),)


def isolate(rows, result):
    if len(rows) != 3 or Q(result["lower"]) == 0:
        return None
    point = Q(result["x"])
    l, r = map(Q, result["range"])
    if point in (l, r):
        return None
    order = sorted(range(3), key=lambda i: evaluate(rows[i], point), reverse=True)
    i, j, k = order
    up, down = (i, j), (j, k)
    f = diff(rows[i], rows[j])
    g = diff(rows[j], rows[k])
    if evaluate(derivative(f), point) < 0:
        up, down = down, up
        f, g = g, f
    for step in range(2, 18):
        h = (r - l) / 2**step
        mid = l + round((point - l) / h) * h
        a, b = mid - h, mid + h
        if a <= l or r <= b:
            continue
        if not (0 < evaluate(f, a) < evaluate(g, a) and 0 < evaluate(g, b) < evaluate(f, b)):
            continue
        df = bernstein(derivative(f), a, b)
        dg = bernstein(derivative(g), a, b)
        if min(df) <= 0 or max(dg) >= 0:
            continue
        sides = [[], []]
        for w in result["cover"]:
            u, v = map(Q, w["slab"])
            for side, x, y in ((0, u, min(a, v)), (1, max(b, u), v)):
                if x < y:
                    p, q = w["pair"]
                    cell = Cell(x, y, {(p, q): bernstein(diff(rows[p], rows[q]), x, y)})
                    sides[side].append(cell.report())
        cap = max(Q(v["bound"]) for side in sides for v in side)
        if cap >= Q(result["lower"]):
            continue
        return {
            "bracket": [str(a), str(b)],
            "order": order,
            "rising": list(up),
            "falling": list(down),
            "derivatives": [list(map(str, df)), list(map(str, dg))],
            "crossing": list(map(str, diff(f, g))),
            "exterior": sides,
            "cap": str(cap),
        }
    return None
