"""Independent rank enumeration on small instances.

For each combination of ascending input orders, all earlier lower
bounds must stay below all later upper bounds. At a feasible radius,
a forced equality can add output comparisons. This checks endpoint
attainment separately and never calls the coordinate-selection algorithm.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, combinations, permutations
from math import factorial
from random import Random

from physics_cas import isotone_bounds as bounds
from physics_cas.casimir_shells import check
from physics_cas.vacuum_series import Box

ZERO = Q(0)


def gap(a, b):
    return max(ZERO, (a - b) / (a + b))


def arrange(column, order, radius):
    """Realise a specified weak order with as few ties as possible.

    The prefix maximum of lower endpoints and suffix minimum of upper
    endpoints are forced bounds. Interior rank weights break every tie
    that is not forced by equality of the two degenerate intervals.
    """
    n = len(order)
    left = list(accumulate((column[i][0] * (1 - radius) for i in order), max))
    right = list(accumulate((column[i][1] * (1 + radius) for i in reversed(order)), min))[::-1]
    values = [None] * n
    for k, i in enumerate(order):
        check(left[k] <= right[k], "Недопустимый порядок измерений")
        values[i] = ((n - k) * left[k] + (k + 1) * right[k]) / (n + 1)
    return values


def edge(i, j, n):
    return 1 << (i * n + j)


def relation(values, ascending):
    return sum(
        edge(i, j, len(values))
        for i, x in enumerate(values)
        for j, y in enumerate(values)
        if i != j and (x <= y if ascending else x >= y)
    )


def plans(column):
    n = len(column)
    expense = [[gap(x, y) for _, y in column] for x, _ in column]
    rows = []
    for order in permutations(range(n)):
        cost = max(expense[i][j] for k, i in enumerate(order) for j in order[k:])
        before = sum(edge(i, j, n) for i, j in combinations(order, 2))
        after = sum(edge(j, i, n) for i, j in combinations(order, 2))
        rows.append((cost, order, before, after))
    return sorted(rows)


def solve(table, uniform):
    """Exact infimum for expanded unions or intersections of data boxes.

    In each input coordinate take a total order refining the data.
    Its cost contains all prefix/suffix inequalities, including self-pairs.
    At the infimum some adjacent positions can be forced to coincide. A
    second check admits the endpoint only if every new comparison also fits.
    """
    cols = [
        [(v.hi, v.lo) if uniform else (v.lo, v.hi) for v in col] for col in zip(*table, strict=True)
    ]
    n, d = len(table), len(cols) - 1
    check(
        n <= 8 and (2 * factorial(n)) ** d <= 2_100_000,
        "Слишком много порядков. Уменьшите число строк или входных величин",
    )
    axes = [plans(c) for c in cols[:-1]]
    weights = [
        (edge(i, j, n), gap(x, y))
        for i, (x, _) in enumerate(cols[-1])
        for j, (_, y) in enumerate(cols[-1])
        if i != j and x > y
    ]
    base = max(gap(x, y) for x, y in cols[-1])

    @cache
    def output_cost(mask):
        return max((v for bit, v in weights if mask & bit), default=ZERO)

    @cache
    def ties(k, order, radius, asc):
        return relation(arrange(cols[k], order, radius), asc)

    best, attained = Q(1), False
    # Lower bounds for later axes also apply when intervals have width.
    floors = [base] * (d + 1)
    for k in reversed(range(d)):
        floors[k] = max(floors[k + 1], axes[k][0][0])

    def visit(k, price, mask, chosen, direction):
        nonlocal best, attained
        cost = max(price, floors[k])
        if cost > best or (cost == best and attained):
            return
        if k < d:
            for order in axes[k]:
                price2 = max(price, order[0])
                if price2 > best or (price2 == best and attained):
                    break
                visit(k + 1, price2, mask & order[2], chosen + (order,), direction + "+")
                visit(k + 1, price2, mask & order[3], chosen + (order,), direction + "-")
            return
        cost = max(cost, output_cost(mask))
        if cost > best or (cost == best and attained):
            return
        weak = -1
        for j, (fee, p, up, down) in enumerate(chosen):
            asc = direction[j] == "+"
            weak &= ties(j, p, cost, asc) if fee == cost else (up if asc else down)
        if cost < best or output_cost(weak) <= cost:
            best, attained = cost, output_cost(weak) <= cost

    visit(0, ZERO, -1, (), "")
    return str(best), attained


def cross(table, result):
    for k in ("union", "intersection"):
        check(
            solve(table, k == "intersection") == (result[k]["infimum"], result[k]["attained"]),
            "Перебор рангов дал другую границу или включение конца",
        )


def cases():
    rng = Random(111)
    counter = {}
    schedule = ((3, 1, 1200), (3, 2, 1200), (4, 2, 1000), (4, 3, 350), (5, 2, 220), (6, 2, 20))
    for n, d, num in schedule:
        for sample in range(num):
            table = []
            for _ in range(n):
                v = [rng.randint(1, 12) for _ in range(d + 1)]
                table.append([Box(Q(x), Q(x + rng.randint(0, 3) * (sample % 2))) for x in v])
            r = bounds.analyze(table)
            cross(table, r)
            status = r["status"]
            counter[status] = counter.get(status, 0) + 1
    return {"seed": 111, "rows_inputs_cases": [list(t) for t in schedule], "counts": counter}
