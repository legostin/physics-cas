"""Exact ratios on two-sided bands. Primal, dual and invisible rays."""

from fractions import Fraction as Q

import sympy as sp

from . import repair_fit as lp
from .contrast import dot
from .resolve_models import check


def invisible(rows, objective):
    # A recession direction of a finite collection of two-sided bands
    # annihilates every row. All such directions are also reversible.
    for vector in sp.Matrix([r.row for r in rows]).nullspace():
        x = tuple(map(Q, vector))
        if d := dot(objective, x):
            return [str(v / d) for v in x]
    return None


def indexing(rows):
    return tuple(range(len(rows[0].row)))


def validate_ray(rows, goal, raw):
    d = tuple(map(Q, raw))
    check(
        len(d) == len(goal) and dot(goal, d) == 1 and all(dot(r.row, d) == 0 for r in rows),
        "Неверное невидимое направление",
    )
    return d


def denominator(rows, form, saved=None):
    ids = indexing(rows)
    if saved is None:
        check(invisible(rows, form.row) is None, "Добавьте границы для знаменателя")
        proof = lp.bounds(rows, ids, form.row)
    else:
        proof = saved["proof"]
    lp.validate_bounds(rows, ids, form.row, proof)
    l, h = lp.endpoints(proof)
    check(l + form.offset > 0, "Знаменатель не отделён от нуля на всей области")
    return {"range": [str(l + form.offset), str(h + form.offset)], "proof": proof}


def linearized(goal, sign, t):
    # sign*N/D <= t iff (sign*n - t*d)·x <= t*d0 - sign*n0, since D>0.
    return (
        tuple(sign * a - t * b for a, b in zip(goal.top.row, goal.bottom.row, strict=True)),
        t * goal.bottom.offset - sign * goal.top.offset,
    )


def extreme(rows, goal, sign, start):
    """Rational Dinkelbach iterations with an attained ratio and a dual bound."""
    point = tuple(map(Q, start))
    ids = indexing(rows)
    for _ in range(128):
        t = sign * goal.at(point)
        row, limit = linearized(goal, sign, t)
        if not any(row):
            check(limit == 0)
            return {"value": str(sign * t), "point": list(map(str, point)), "dual": {}}
        best = lp.extreme(rows, ids, row)
        score = Q(best["bound"])
        check(score >= limit)
        if score == limit:
            return {"value": str(sign * t), "point": best["point"], "dual": best["dual"]}
        point = tuple(map(Q, best["point"]))
    raise ArithmeticError("Исчерпан бюджет оптимизации отношения")


def validate_edge(rows, goal, sign, item):
    check(set(item) == {"value", "point", "dual"})
    ids = indexing(rows)
    x = lp.validate_point(rows, ids, item["point"], Q(1))
    v = Q(item["value"])
    check(v == goal.at(x), "Граница эффекта не достигнута")
    row, limit = linearized(goal, sign, sign * v)
    w = lp.unpack(item["dual"], len(rows))
    center, width = lp.interval(rows, w)
    check(
        all(lp.column(rows, w, i) == row[i] for i in ids) and center + width == limit,
        "Неверная двойственная граница",
    )
    return x


def interval(rows, goal, start, saved=None):
    if saved is not None:
        ray = saved.get("ray")
    else:
        ray = invisible(rows, goal.top.row)
    if ray is not None:
        d = validate_ray(rows, goal.top.row, ray)
        check(dot(goal.bottom.row, d) == 0)
        return {"ray": ray, "range": None}
    edges = []
    for i, sign in enumerate((-1, 1)):
        edge = extreme(rows, goal, sign, start) if saved is None else saved["edges"][i]
        validate_edge(rows, goal, sign, edge)
        edges.append(edge)
    return {"edges": edges, "range": [e["value"] for e in edges]}


def null_point(rows, goal, domain, start):
    if domain["range"] is None:
        base = tuple(map(Q, start))
        x = [a - goal.top.at(base) * Q(b) for a, b in zip(base, domain["ray"], strict=True)]
    else:
        lo, hi = map(Q, domain["range"])
        if lo > 0 or hi < 0:
            return None
        l, h = (tuple(map(Q, e["point"])) for e in domain["edges"])
        a, b = goal.top.at(l), goal.top.at(h)
        # The numerator is affine. Interpolating ratios would be incorrect.
        t = -a / (b - a) if a != b else Q(0)
        x = [(1 - t) * u + t * v for u, v in zip(l, h, strict=True)]
    lp.validate_point(rows, indexing(rows), x, Q(1))
    check(goal.at(x) == 0)
    return list(map(str, x))
