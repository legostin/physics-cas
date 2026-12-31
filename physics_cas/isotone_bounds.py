"""Coordinatewise monotonicity under independent relative errors.

All data are positive rationals or enclosing intervals. The output is the
last column. A sign is fixed per input, across the entire table. In signed
coordinates the theorem IsotoneFit.boxes reduces feasibility to pairs.
"""

from fractions import Fraction as Q
from itertools import combinations, product

from .casimir_shells import check
from .vacuum_series import Box

ZERO = Q(0)


def signs(d):
    return ("".join(s) for s in product("+-", repeat=d))


def gap(a, b):
    """Least t >= 0 giving a*(1-t) <= b*(1+t)."""
    return (a - b) / (a + b) if a > b else ZERO


def compare(table, direction, adverse):
    """For a given sign pattern choose favourable or adverse endpoints.

    For i != j these endpoint choices can be made simultaneously for
    all coordinates of this pair. The adverse choices of different pairs
    need not be consistent. The sharp worst cost for one orientation
    is the maximum of the individual worst costs.
    """
    out = ZERO
    pairs = []
    for i, row in enumerate(table):
        a = row[-1].hi if adverse else row[-1].lo
        for j, other in enumerate(table):
            b = other[-1].lo if adverse else other[-1].hi
            if i == j or a <= b:
                continue
            distances = []
            for k, s in enumerate(direction):
                u, v = (row[k], other[k]) if s == "+" else (other[k], row[k])
                x, y = (u.lo, v.hi) if adverse else (u.hi, v.lo)
                if x > y:
                    break
                distances.append(gap(y, x))
            else:
                e = gap(a, b)
                out = max(out, e)
                r = min(e, *distances)
                # Equality of inputs still orders them. Equality of
                # outputs eliminates a strict reversal.
                pairs.append((r, r < e, i, j))
    return out, pairs


def cover(size, groups):
    """Smallest set of rows excluding every sign pattern on small tables."""
    if any(not g for g in groups):
        return []
    if size > 14:
        # Keep a short certificate without claiming smallest cardinality.
        return sorted({i for g in groups for i in max(g)[2:]})
    bits = [[0] * size for _ in range(size)]
    for ix, group in enumerate(groups):
        for _, _, i, j in group:
            bits[min(i, j)][max(i, j)] |= 1 << ix
    target = (1 << len(groups)) - 1
    for k in range(2, size + 1):
        for subset in combinations(range(size), k):
            mask = 0
            for i, j in combinations(subset, 2):
                mask |= bits[i][j]
            if mask == target:
                return list(subset)
    raise AssertionError("Missing cover")


def choose_strict(column, score, edges):
    """Strict selection along a transitive relation with positive slack."""
    delta = min(
        (
            (column[i].hi - column[j].lo) / (score[i] - score[j])
            for i, js in enumerate(edges)
            for j in js
        ),
        default=Q(1),
    )
    check(delta > 0, "Нулевой запас при выборе координаты")
    return [
        max([column[i].lo] + [column[j].lo + delta * (score[i] - score[j]) for j in js])
        for i, js in enumerate(edges)
    ]


def realize(boxes, direction):
    """Construct a single table meeting all boxes.

    Contract one coordinate at a time, keeping other intervals unchanged.
    Each transitive relation contains the strict comparisons needed
    to prevent a forced output reversal in that step.
    """
    check(all(len(row) == len(direction) + 1 for row in boxes), "Размерность таблицы")
    cols = [
        [v if s == "+" else v.scale(-1) for v in col]
        for s, col in zip(direction, zip(*(row[:-1] for row in boxes), strict=True), strict=True)
    ]
    n = len(boxes)
    a = [row[-1].lo for row in boxes]
    b = [row[-1].hi for row in boxes]
    for k, column in enumerate(cols):
        edges = [
            [
                j
                for j in range(n)
                if a[i] > b[j] and all(c[i].hi <= c[j].lo for d, c in enumerate(cols) if d != k)
            ]
            for i in range(n)
        ]
        vals = choose_strict(column, a, edges)
        cols[k] = [Box(y, y) for y in vals]
    x = [tuple(c[i].lo for c in cols) for i in range(n)]
    y = [
        max(a[j] for j in range(n) if all(u <= v for u, v in zip(x[j], p, strict=True))) for p in x
    ]
    return [
        [*(u if s == "+" else -u for u, s in zip(p, direction, strict=True)), v]
        for p, v in zip(x, y, strict=True)
    ]


def verify_fit(boxes, direction, rows):
    check(
        len(boxes) == len(rows)
        and all(len(row) == len(direction) + 1 for row in rows)
        and all(s in "+-" for s in direction)
        and all(
            c.lo <= v <= c.hi
            for box, row in zip(boxes, rows, strict=True)
            for c, v in zip(box, row, strict=True)
        ),
        "Свидетель вне разрешённых интервалов",
    )
    for u in rows:
        for v in rows:
            if u[-1] > v[-1]:
                check(
                    any(u[k] > v[k] if s == "+" else u[k] < v[k] for k, s in enumerate(direction)),
                    "Нарушена монотонность свидетеля",
                )


def expanded(table, r, uniform):
    def band(v):
        a, b = (v.hi, v.lo) if uniform else (v.lo, v.hi)
        return Box(a * (1 - r), b * (1 + r))

    return [[band(v) for v in row] for row in table]


def witness(table, limit, uniform):
    cost, closed, direction = limit
    r = cost + (1 - cost) / 10**10 if closed else cost
    boxes = expanded(table, r, uniform)
    rows = realize(boxes, direction)
    verify_fit(boxes, direction, rows)
    return {
        "infimum": str(cost),
        "attained": not closed,
        "fit": {
            "direction": direction,
            "radius": str(r),
            "rows": [list(map(str, w)) for w in rows],
        },
    }


def analyze(table):
    n = len(table)
    check(
        2 <= n <= 256
        and 2 <= len(table[0]) <= 7
        and n * n * 2 ** (len(table[0]) - 1) <= 300000
        and all(
            len(row) == len(table[0])
            and all(
                isinstance(a, Box) and isinstance(a.lo, Q) and isinstance(a.hi, Q) and 0 < a.lo
                for a in row
            )
            for row in table
        ),
        "Нужна прямоугольная таблица положительных рациональных интервалов в пределах бюджета",
    )
    cases, groups = {}, []
    favourable, adverse = [], []
    exact = all(x.lo == x.hi for row in table for x in row)
    for direction in signs(len(table[0]) - 1):
        lo, pairs = compare(table, direction, False)
        hi, bad = (lo, pairs) if exact else compare(table, direction, True)
        low = max(pairs, default=(ZERO, False))[:2]
        high = max(bad, default=(ZERO, False))[:2]
        check(low <= high and lo <= hi, "Несогласованные границы")
        favourable.append((*low, direction))
        adverse.append((*high, direction))
        groups.append(pairs)
        item = {
            "fixed_inputs": [str(lo), str(hi)],
            "joint": [str(low[0]), str(high[0])],
            "attained": [not low[1], not high[1]],
        }
        if pairs:
            r, closed, i, j = max(pairs)
            item["obstruction"] = {"pair": [i, j], "radius": str(r), "closed": closed}
        cases[direction] = item
    a, b = min(favourable), min(adverse)
    # To give a common fit for *every* true table, intersections of
    # corrected cells also need to be individually nonempty.
    width = max(gap(v.hi, v.lo) for row in table for v in row)
    u = max(b, (width, False, b[2]))
    lower = witness(table, a, False)
    upper = lower if exact else witness(table, u, True)
    if a[:2] > (ZERO, False):
        status = "excluded"
    elif b[:2] == (ZERO, False):
        status = "compatible"
    else:
        status = "unresolved"
    core = cover(n, groups)
    check(bool(core) == (status == "excluded"), "Отсутствует свидетельство")
    return {
        "status": status,
        "observations": [[v.record() for v in row] for row in table],
        "orientations": cases,
        "pair_cover": core,
        "minimum_cover": bool(core) and n <= 14,
        "fixed_inputs": [str(min(Q(v["fixed_inputs"][i]) for v in cases.values())) for i in (0, 1)],
        "joint": [str(a[0]), str(b[0])],
        "union": lower,
        "intersection": upper,
    }
