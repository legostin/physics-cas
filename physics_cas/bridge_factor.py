"""Sharp multiplicative rank-one tolerance for an incomplete positive table.

Each row gives l <= f(axis) g(setting) <= R h. An alternating cycle with
d settings gives a lower bound on R^d. At the worst cycle, working in d-th
powers allows an exact positive completion over the rational numbers.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

from .bridge_models import check


def table(p):
    entries = {}
    for domain in p.domains:
        for row in domain.train + (domain.test if p.separation == "all" else ()):
            check(row.y[0] > 0, "Для проверки разделимости нужны положительные полосы")
            entries[f"{domain.name}.{row.name}"] = (row.axis, (domain.name, row.values), *row.y)
    check(
        len(entries) <= 512 and len({v[0] for v in entries.values()}) <= 48,
        "Слишком большая таблица разделимости",
    )
    return entries


def solve(p):
    rows = table(p)
    axes = sorted({v[0] for v in rows.values()})
    groups = defaultdict(list)
    for key, (_, setting, _, _) in rows.items():
        groups[setting].append(key)
    edges = {}
    for labels in groups.values():
        for a, b in product(labels, repeat=2):
            # f(i) <= R * h(a)/l(b) * f(j)
            i, j = rows[a][0], rows[b][0]
            gain = rows[b][2] / rows[a][3]
            if (i, j) not in edges or gain > edges[i, j][0]:
                edges[i, j] = (gain, [a, b])
    bound, d, cycle = Q(1), 1, []
    for origin in axes:
        paths = {origin: (Q(1), [])}
        for size in range(1, len(axes) + 1):
            after = {}
            for (i, j), (gain, pair) in edges.items():
                if i in paths:
                    v = paths[i][0] * gain
                    if j not in after or v > after[j][0]:
                        after[j] = (v, paths[i][1] + [pair])
            paths = after
            if origin in paths and paths[origin][0] ** d > bound**size:
                bound, d, cycle = paths[origin][0], size, paths[origin][1]
    x = {i: Q(1) for i in axes}
    for _ in range(len(axes) - 1):
        for (i, j), (gain, _) in edges.items():
            x[i] = min(x[i], bound * x[j] / gain**d)
    y = {
        setting: max(rows[k][2] ** d / x[rows[k][0]] for k in keys)
        for setting, keys in groups.items()
    }
    return verify(
        p,
        {
            "degree": d,
            "ratio": str(bound),
            "cycle": cycle,
            "powers": {key: [str(x[i]), str(y[j])] for key, (i, j, _, _) in rows.items()},
        },
    )


def verify(p, item):
    rows = table(p)
    d, r, c = item["degree"], Q(item["ratio"]), item["cycle"]
    check(type(d) is int and 1 <= d <= 48 and r >= 1 and isinstance(c, list))
    check(set(item) == {"powers", "ratio", "cycle", "degree"} and set(item["powers"]) == set(rows))
    if c:
        check(len(c) == d and all(isinstance(pair, list) and len(pair) == 2 for pair in c))
        for i, (a, b) in enumerate(c):
            check(rows[a][1] == rows[b][1] and rows[b][0] == rows[c[(i + 1) % d][0]][0])
        check(prod(rows[b][2] / rows[a][3] for a, b in c) == r)
    else:
        check(d == r == 1)
    axes, settings = {}, {}
    for label, (x, u, l, h) in rows.items():
        a, b = map(Q, item["powers"][label])
        check(a > 0 and b > 0 and axes.setdefault(x, a) == a and settings.setdefault(u, b) == b)
        check(l**d <= a * b <= h**d * r, "Неверное заполнение таблицы")
    return item
