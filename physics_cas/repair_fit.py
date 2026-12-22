"""Sparse contrasts, exact interval regression and independently checkable optima."""

from fractions import Fraction as Q

from .cone import maximize
from .contrast import dot
from .repair_models import check


def restrict(row, ids):
    return tuple(row[i] for i in ids)


def pack(w):
    return {str(i): str(x) for i, x in sorted(w.items()) if x}


def unpack(weights, n):
    check(isinstance(weights, dict))
    out = {int(i): Q(v) for i, v in weights.items()}
    check(all(0 <= i < n for i in out) and pack(out) == weights)
    return out


def interval(rows, w):
    center = sum((v * rows[i].residual for i, v in w.items()), Q(0))
    width = sum((abs(v) * rows[i].width for i, v in w.items()), Q(0))
    return center, width


def column(rows, w, j):
    return sum((v * rows[i].row[j] for i, v in w.items()), Q(0))


def zero_columns(rows, w):
    return {j for j in range(len(rows[0].row)) if column(rows, w, j) == 0}


def eliminate(rows, ids):
    """Return a separating contrast as soon as a dependent row rejects the
    support. Otherwise return a solution if the central data fit exactly.
    """
    pivots = {}
    exact = True
    for i, row in enumerate(rows):
        v = list(restrict(row.row, ids))
        w = {i: Q(1)}
        for j, (a, b) in pivots.items():
            scale = v[j]
            if scale:
                v = [x - scale * y for x, y in zip(v, a, strict=True)]
                for t, y in b.items():
                    w[t] = w.get(t, Q(0)) - scale * y
        j = next((t for t, x in enumerate(v) if x), None)
        if j is None:
            center, width = interval(rows, w)
            if abs(center) > width:
                sign = 1 if center > 0 else -1
                return {t: sign * y for t, y in w.items() if y}, None
            if center:
                exact = False
            continue
        pivots[j] = ([x / v[j] for x in v], {t: y / v[j] for t, y in w.items() if y})
    if not exact:
        return None, None
    point = [Q(0)] * len(ids)
    for j, (a, w) in reversed(pivots.items()):
        point[j] = interval(rows, w)[0] - dot(a, point)
    return None, tuple(point)


def optimize(rows, ids, goal=None):
    """Free coefficients x+ - x-. Without a goal minimize a shared multiplier
    of the errors, preserving exact equalities when an error is zero.
    """
    cols = [tuple(x for row in rows for x in (row.row[i], -row.row[i])) for i in ids]
    cols += [tuple(-v for v in col) for col in cols]
    rhs = tuple(x for row in rows for x in (row.residual, -row.residual))
    if goal is None:
        rewards = [Q(0)] * len(cols) + [Q(-1)]
        cols.append(tuple(-row.width for row in rows for _ in range(2)))
    else:
        rhs = tuple(x + rows[i // 2].width for i, x in enumerate(rhs))
        rewards = [*goal, *(-x for x in goal)]
    solution = maximize(cols, rhs, rewards)
    point = (
        tuple(solution.x[i] - solution.x[i + len(ids)] for i in range(len(ids)))
        if solution.feasible
        else ()
    )
    sign = -1 if goal is None else 1
    w = {
        i: sign * (a - b)
        for i, (a, b) in enumerate(zip(solution.prices[::2], solution.prices[1::2], strict=True))
        if a != b
    }
    return solution, point, w


def fit(rows, ids):
    bad, point = eliminate(rows, ids)
    if bad is not None:
        return {"conflict": pack(bad)}
    if point is not None:
        return {"scale": "0", "point": list(map(str, point)), "dual": {}}
    sol, point, w = optimize(rows, ids)
    if not sol.feasible or -sol.value > 1:
        return {"conflict": pack(w)}
    return {"scale": str(-sol.value), "point": list(map(str, point)), "dual": pack(w)}


def extreme(rows, ids, goal):
    if not any(goal):
        return None
    sol, point, w = optimize(rows, ids, goal)
    check(sol.feasible)
    return {"bound": str(sol.value), "point": list(map(str, point)), "dual": pack(w)}


def bounds(rows, ids, goal):
    return [extreme(rows, ids, tuple(sign * x for x in goal)) for sign in (-1, 1)]


def endpoints(b):
    l, h = b
    return (-Q(l["bound"]), Q(h["bound"])) if l is not None else (Q(0), Q(0))


def validate_point(rows, ids, raw, scale):
    point = tuple(map(Q, raw))
    check(len(point) == len(ids) and 0 <= scale <= 1)
    check(
        all(abs(dot(restrict(r.row, ids), point) - r.residual) <= scale * r.width for r in rows),
        "Коэффициенты не удовлетворяют измерениям",
    )
    return point


def validate_conflict(rows, ids, raw):
    w = unpack(raw, len(rows))
    center, width = interval(rows, w)
    check(
        center > width and all(column(rows, w, j) == 0 for j in ids), "Не доказана несовместимость"
    )
    return w


def validate_fit(rows, ids, item):
    if "conflict" in item:
        check(set(item) == {"conflict"})
        validate_conflict(rows, ids, item["conflict"])
        return
    check(set(item) == {"scale", "point", "dual"})
    scale = Q(item["scale"])
    validate_point(rows, ids, item["point"], scale)
    w = unpack(item["dual"], len(rows))
    if scale:
        v, t = interval(rows, w)
        check(
            all(column(rows, w, j) == 0 for j in ids) and t > 0 and v == scale * t,
            "Не подтверждён оптимум",
        )
    else:
        check(not w)


def validate_bounds(rows, ids, goal, pair):
    for sign, item in zip((-1, 1), pair, strict=True):
        if not any(goal):
            check(item is None)
            continue
        check(set(item) == {"point", "bound", "dual"})
        point = validate_point(rows, ids, item["point"], Q(1))
        w = unpack(item["dual"], len(rows))
        v, t = interval(rows, w)
        check(all(column(rows, w, j) == sign * x for j, x in zip(ids, goal, strict=True)))
        check(v + t == Q(item["bound"]) == sign * dot(goal, point), "Не подтверждена проекция")
