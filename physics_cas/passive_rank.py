"""An order obstruction uniform over all real autonomous linear propagators."""

from fractions import Fraction as Q
from itertools import product

import sympy as sp

from . import repair_fit as lp
from .cone import maximize
from .contrast import dot
from .passive_models import check


def windows(p, shifts):
    result = []
    for c in p.channels:
        ys = p.series[c]
        for i in range(len(ys) - shifts[-1]):
            row = tuple(ys[i + j] for j in shifts)
            if None not in row:
                result.append((c, i, row))
    return result


def radius(rows, s, saved):
    # max s·z subject to |H z| <= 1, via its low-row-count dual
    # min ||w||_1 subject to H^T w = s. Costs are independent of y.
    if saved is None:
        cols = [row + tuple(-v for v in row) for row in rows]
        cols += [tuple(-v for v in col) for col in cols]
        sol = maximize(cols, s + tuple(-v for v in s), [-1] * len(cols))
        check(sol.feasible)
        n = len(rows)
        z = tuple(sol.prices[i + len(s)] - sol.prices[i] for i in range(len(s)))
        w = {i: sol.x[i] - sol.x[i + n] for i in range(n) if sol.x[i] != sol.x[i + n]}
    else:
        z = tuple(map(Q, saved["point"]))
        w = lp.unpack(saved["dual"], len(rows))
    check(len(z) == len(s) and all(abs(dot(row, z)) <= 1 for row in rows))
    check(all(sum(u * rows[i][j] for i, u in w.items()) == t for j, t in enumerate(s)))
    value = dot(s, z)
    check(value == sum(map(abs, w.values())) > 0)
    return {"sign": list(s), "point": list(map(str, z)), "dual": lp.pack(w), "radius": str(value)}


def obstruction(p, shifts, saved=None):
    table = windows(p, shifts)
    result = {"shifts": list(shifts), "windows": len(table)}
    if not table:
        return result | {"status": "missing"}
    rows = [row for _, _, row in table]
    kernel = sp.Matrix(rows).nullspace()
    if kernel:
        v = list(map(Q, kernel[0]))
        check(any(v) and all(not dot(row, v) for row in rows))
        return result | {"status": "dependent", "kernel": list(map(str, v)), "lower": "0"}
    proofs = []
    for k, t in enumerate(product((1, -1), repeat=len(shifts) - 1)):
        old = None if saved is None else saved["signs"][k]
        check(saved is None or isinstance(old, dict))
        proofs.append(radius(rows, (1, *t), old))
    best = max(proofs, key=lambda r: Q(r["radius"]))
    lower = 1 / Q(best["radius"])
    z = [Q(v) * lower for v in best["point"]]
    check(sum(map(abs, z)) == 1 and max(abs(dot(row, z)) for row in rows) == lower)
    return result | {
        "status": "excluded" if lower > p.error else "unresolved",
        "signs": proofs,
        "lower": str(lower),
        "minimizer": list(map(str, z)),
    }


def scan(p, saved=None):
    trials = []
    for i, h in enumerate(p.shifts):
        old = None if saved is None else saved["trials"][i]
        check(saved is None or isinstance(old, dict))
        trials.append(obstruction(p, h, old))
    best = {}
    order = 0
    for i, item in enumerate(trials):
        d = str(len(item["shifts"]) - 1)
        if item["status"] == "excluded":
            order = max(order, int(d) + 1)
        if "lower" in item and (d not in best or Q(item["lower"]) > Q(trials[best[d]]["lower"])):
            best[d] = i
    return {"trials": trials, "best": best, "dimension_at_least": order}
