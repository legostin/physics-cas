"""Exact shape-only tests with one response gain per system.

Recover a feasible set by difference constraints in multiplicative form.
Products below one on directed cycles yield forbidden subsets.
"""

from fractions import Fraction as Q
from math import prod

from .scaling_laws import require


def matrix(systems, factor, mode):
    """For each ordered pair i,j find the tightest upper bound on d_i/d_j.
    Sweep in x instead of comparing all pairs of radii within each pair.
    """
    labels = {s.name: i for i, s in enumerate(systems)}
    bounds = [s.scale[-1] for s in systems]
    points = []
    for s in systems:
        require(
            len(s.scale) == 2 and s.scale[0] == (1, 1),
            "Для проверки формы нужен один точный аргумент",
        )
        i = labels[s.name]
        for r in s.rows:
            x, h = r.x[0]
            require(x == h, "Для проверки формы нужны точные аргументы")
            l, u = r.y[0] / factor, r.y[1] * factor
            points.append((x, i, l, u))
            if mode == "baseline":
                bounds[i] = (max(bounds[i][0], x / u), bounds[i][1])
    points.sort()
    w = [[a[1] / b[0] for b in bounds] for a in bounds]
    for reverse in (False, True):
        if reverse and mode == "monotone":
            break
        active = {}
        values = list(reversed(points)) if reverse else points
        j = 0
        while j < len(values):
            first = j
            x = values[j][0]
            while j < len(values) and values[j][0] == x:
                _, i, l, _ = values[j]
                active[i] = max(active.get(i, 0), l / x if reverse else l)
                j += 1
            for _, k, _, u in values[first:j]:
                right = u / x if reverse else u
                for i, left in active.items():
                    # Compare before reducing a rational number.
                    old = w[i][k]
                    if (
                        right.numerator * left.denominator * old.denominator
                        < old.numerator * left.numerator * right.denominator
                    ):
                        w[i][k] = right / left
    return bounds, w


def cycle(w, ids):
    return prod(w[i][ids[(j + 1) % len(ids)]] for j, i in enumerate(ids))


def potentials(bounds, w, nodes):
    """Shortest products or an actual cycle, with the anchor eliminated."""
    if not nodes:
        return {}, None
    values = {i: Q(1) for i in nodes}
    paths = {i: [i] for i in nodes}
    changed = sorted(nodes)
    while changed:
        new = values.copy()
        traces = paths.copy()
        for i in sorted(nodes):
            row = w[i]
            optimum = new[i]
            j = None
            for k in changed:
                r, v = row[k], values[k]
                if (
                    r.numerator * v.numerator * optimum.denominator
                    < optimum.numerator * r.denominator * v.denominator
                ):
                    j = k
                    optimum = r * v
            if j is not None:
                if i in paths[j]:
                    bad = [i] + paths[j][: paths[j].index(i)]
                    require(cycle(w, bad) < 1)
                    return None, bad
                new[i] = optimum
                traces[i] = [i] + paths[j]
        changed = [k for k in sorted(nodes) if values[k] != new[k]]
        values, paths = new, traces
    multiplier = max(bounds[i][0] / v for i, v in values.items())
    return {i: v * multiplier for i, v in values.items()}, None


def graph(nodes, edges):
    adj = {i: set() for i in nodes}
    for edge in edges:
        if len(edge) == 2:
            i, j = edge
            adj[i].add(j)
            adj[j].add(i)
    return adj


def cover(nodes, adj):
    """A partition into cliques of pairwise contradictions."""
    remaining = set(nodes)
    parts = []
    while remaining:
        part = []
        choices = set(remaining)
        while choices:
            j = min(choices, key=lambda k: (len(adj[k] & remaining), k))
            part.append(j)
            remaining.remove(j)
            choices.intersection_update(adj[j])
        parts.append(part)
    return parts


def reduce_edges(nodes, edges):
    forced = {next(iter(e)) for e in edges if len(e) == 1}
    nodes = nodes - forced
    return nodes, [e for e in edges if e <= nodes]


def branch(nodes, edges, i, take):
    return reduce_edges(nodes - {i}, [e - {i} if take else e for e in edges if take or i not in e])


def independent(nodes, edges):
    """Maximum independent set for the accumulated forbidden subsets."""
    nodes, edges = reduce_edges(nodes, edges)
    best = set()
    visits = 0

    def search(nodes, edges, chosen):
        nonlocal best, visits
        visits += 1
        require(visits <= 50000, "Превышен предел ветвлений")
        if not edges:
            if len(chosen) + len(nodes) > len(best):
                best = chosen | nodes
            return None
        free = nodes - set().union(*edges)
        chosen = chosen | free
        nodes = nodes - free
        adj = graph(nodes, edges)
        groups = cover(nodes, adj)
        if len(groups) + len(chosen) <= len(best):
            return None
        degree = {i: len(adj[i]) for i in nodes}
        for e in edges:
            if len(e) > 2:
                for i in e:
                    degree[i] += 2
        i = max(nodes, key=lambda x: (degree[x], -x))
        left = search(*branch(nodes, edges, i, False), chosen)
        right = search(*branch(nodes, edges, i, True), chosen | {i})
        return [i, left, right]

    tree = search(nodes, edges, set())
    return best, tree, visits


def solve(bounds, w):
    nodes = set(range(len(bounds)))
    cycles = [[i] for i in sorted(nodes) if w[i][i] < 1]
    available = sorted(nodes - {v[0] for v in cycles})
    for i in available:
        for j in available:
            if i < j and w[i][j] * w[j][i] < 1:
                cycles.append([i, j])
    first = len(cycles)
    for _ in range(500):
        selected, tree, visits = independent(nodes, [frozenset(c) for c in cycles])
        values, bad = potentials(bounds, w, selected)
        if bad is None:
            return {
                "size": len(selected),
                "gains": {str(i): str(v) for i, v in values.items()},
                "cycles": cycles,
                "extra": len(cycles) - first,
                "tree": tree,
                "visits": visits,
            }
        cycles.append(bad)
    raise ValueError("Превышен предел поиска конфликтов")
