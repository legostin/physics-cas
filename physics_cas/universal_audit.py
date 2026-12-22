"""Verify the shape bound from a primal assignment and forbidden subsets.

Construct an actual response from the proposed gains. Check every cycle by
comparing the original rows directly. Replay a cardinality bound on the tree
without searching for gains, cycles or a maximum subset.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod

from .lab import encode
from .scaling_laws import require
from .universal_shape import cover


def valid(ok):
    require(ok, "Не подтверждена граница совместимости систем")


def verify_curve(systems, factor, mode, gains):
    points = []
    for i, d in gains.items():
        lo, hi = systems[i].scale[-1]
        valid(lo <= d <= hi)
        for row in systems[i].rows:
            x = row.x[0][0]
            points.append((x, row.y[0] * d / factor, row.y[1] * d * factor))
    values = {}
    last = Q(0)
    for x, l, _ in sorted(points):
        last = max(last, l, x if mode == "baseline" else Q(0))
        values[x] = last
    if mode != "monotone":
        ratio = Q(0)
        for x in sorted(values, reverse=True):
            ratio = max(ratio, values[x] / x)
            values[x] = x * ratio
    for x, l, h in points:
        valid(l <= values[x] <= h)
    for x, y in zip(sorted(values), sorted(values)[1:]):
        valid(values[x] <= values[y])
        if mode != "monotone":
            valid(values[x] / x >= values[y] / y)
    return values


def direct_edges(systems, factor, mode):
    # Use row pairs only where the certificate actually requests an edge.
    @lru_cache(None)
    def edge(i, j):
        a, b = systems[i], systems[j]
        bottom = b.scale[-1][0]
        if mode == "baseline":
            bottom = max(bottom, max(r.x[0][0] / (r.y[1] * factor) for r in b.rows))
        result = a.scale[-1][1] / bottom
        for u in a.rows:
            x = u.x[0][0]
            for v in b.rows:
                y = v.x[0][0]
                if x <= y:
                    result = min(result, v.y[1] * factor**2 / u.y[0])
                elif mode != "monotone":
                    result = min(result, x * v.y[1] * factor**2 / (y * u.y[0]))
        return result

    return edge


def verify_tree(nodes, cycles, tree, size):
    visits = 0

    def walk(t, yes, no):
        nonlocal visits
        visits += 1
        valid(visits <= 50000 and len(yes) <= size)
        if t is not None:
            i, left, right = t
            valid(type(i) is int and i in nodes - yes - no)
            walk(left, yes, no | {i})
            walk(right, yes | {i}, no)
            return
        active = nodes - yes - no
        residual = {edge - yes for edge in cycles if edge.isdisjoint(no)}
        valid(frozenset() not in residual)
        available = {i for i in active if frozenset([i]) not in residual}
        graph = {i: set() for i in available}
        for pair in residual:
            if len(pair) == 2 and pair <= available:
                i, j = pair
                graph[i].add(j)
                graph[j].add(i)
        groups = cover(available, graph)
        valid(set().union(*groups) == available)
        for group in groups:
            valid(all(frozenset((i, j)) in residual for i, j in combinations(group, 2)))
        valid(len(yes) + len(groups) <= size)

    walk(tree, set(), set())
    return visits


def verify_shape(systems, factor, mode, item):
    valid(
        isinstance(item, dict)
        and set(item) == {"size", "gains", "cycles", "tree", "visits", "extra"}
    )
    valid(all(type(item[k]) is int for k in ("size", "extra", "visits")))
    valid(isinstance(item["gains"], dict) and isinstance(item["cycles"], list))
    nodes = set(range(len(systems)))
    gains = {int(i): Q(v) for i, v in item["gains"].items()}
    valid({str(i): str(v) for i, v in gains.items()} == item["gains"])
    valid(set(gains) <= nodes and len(gains) == item["size"])
    verify_curve(systems, factor, mode, gains)
    edge = direct_edges(systems, factor, mode)
    cycles = []
    for c in item["cycles"]:
        valid(
            isinstance(c, list)
            and c
            and all(type(i) is int for i in c)
            and len(c) == len(set(c))
            and set(c) <= nodes
        )
        valid(prod(edge(i, j) for i, j in zip(c, c[1:] + c[:1], strict=True)) < 1)
        cycles.append(frozenset(c))
    valid(sum(len(c) > 2 for c in cycles) == item["extra"])
    valid(verify_tree(nodes, cycles, item["tree"], item["size"]) == item["visits"])


def audit(report):
    from .universal_search import run

    result = run(report["input"], saved=report)
    valid(encode(result) == encode(report))
    return report
