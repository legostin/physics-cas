"""Adaptive disjunction proof using endpoint polynomials and local positive sums."""

from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm

from .ceiling_cones import lift, rays, substitute, unit


def interval(pair):
    """All w with (1-w)*F+w*G coefficientwise nonnegative."""
    f, g = pair
    lo, hi = Q(0), Q(1)
    for key in f.keys() | g.keys():
        x, y = f.get(key, 0), g.get(key, 0)
        if x >= 0 and y >= 0:
            continue
        if x < 0 and y < 0:
            return None
        if x < 0:
            lo = max(lo, Q(-x, y - x))
        else:
            hi = min(hi, Q(-x, y - x))
        if lo > hi:
            return None
    return lo, hi


def simplest(lo, hi):
    """A rational in the closed interval by a continued fraction."""
    prefix = []
    while True:
        n = lo.numerator // lo.denominator
        if lo == n or hi >= n + 1:
            answer = Q(n if lo == n else n + 1)
            break
        prefix.append(n)
        lo, hi = 1 / (hi - n), 1 / (lo - n)
    for n in reversed(prefix):
        answer = n + 1 / answer
    return answer


def split(pair, i, j, a, b):
    return tuple(substitute(f, i, j, a, b) for f in pair)


def rank(pair):
    if interval(pair):
        return 0
    return 1 + min(sum(x < 0 for x in f.values()) for f in pair)


def primitive(pt):
    g = gcd(*pt)
    return tuple(x // g for x in pt)


def max_ray(d, order):
    return 10**12 if d == 2 else order


def stationary(ps, pairs, n, d, cap):
    """Exact minimisers along two-variable quadratic faces outside the small grid."""
    if d != 2:
        return []
    extra = set()
    for i, j in pairs:
        mixed = tuple(int(k in (i, j)) for k in range(n))
        for f in ps:
            c = f.get(mixed, 0)
            if c >= 0:
                continue
            for k in (i, j):
                v = f.get(unit(n, k, 2), 0)
                if v > 0:
                    a, b = primitive((-c, 2 * v))
                    if cap < max(a, b) <= max_ray(d, cap):
                        extra.add((a, b) if k == i else (b, a))
    return sorted(extra, key=lambda z: (sum(z), *z))


def search(pair, n, d, depth, order, budget):
    # Scaling must be common to both forms to preserve each mixing interval.
    scale = lcm(*(c.denominator for f in pair for c in f.values()))
    base = tuple({k: int(c * scale) for k, c in f.items() if c} for f in pair)
    n_nodes = 0
    n_rays = 0
    retries = 0
    cap = order

    def node(ps, left):
        nonlocal n_nodes, n_rays
        n_nodes += 1
        for i in range(n):
            if all(f.get(unit(n, i, d), 0) < 0 for f in ps):
                return unit(n, i)
        if all(sum(f.values()) < 0 for f in ps):
            return (1,) * n
        mix = interval(ps)
        if mix:
            return {"weight": str(simplest(*mix))}
        if not left:
            return None
        pairs = sorted(
            {
                ij
                for f in ps
                for m, c in f.items()
                if c < 0
                for ij in combinations((k for k, v in enumerate(m) if v), 2)
            }
        )
        # Opposite signs on different pure powers can also force a split.
        if not pairs:
            pairs = list(combinations(range(n), 2))
        best = None
        for a, b in (*rays(cap), *stationary(ps, pairs, n, d, cap)):
            for i, j in pairs:
                if n_rays >= budget:
                    break
                n_rays += 1
                u = split(ps, i, j, a, b)
                on = [f.get(unit(n, j, d), 0) for f in u]
                if max(on) < 0:
                    return lift(unit(n, j), i, j, a, b)
                v = split(ps, j, i, b, a)
                scores = rank(u), rank(v)
                key = (
                    max(scores) > 0,
                    not all(x == 0 for x in on),
                    sum(scores),
                    min(scores),
                    a + b,
                    i,
                    j,
                    a,
                    b,
                )
                if best is None or key < best[0]:
                    best = (key, u, v)
            if n_rays >= budget or (best and not best[0][0]):
                break
        if best is None:
            return None
        (*_, i, j, a, b), u, v = best
        x = node(u, left - 1)
        if isinstance(x, tuple):
            return lift(x, i, j, a, b)
        y = node(v, left - 1)
        if isinstance(y, tuple):
            return lift(y, j, i, b, a)
        if x is None or y is None:
            return None
        return {"ray": [i, j, a, b], "left": x, "right": y}

    # A good local split at high order can be a poor global choice.
    # Retry smaller fans under the original common budget.
    result = node(base, depth)
    while result is None and cap > 1 and n_rays < budget and depth > 0:
        cap = max(1, cap // 2)
        retries += 1
        result = node(base, depth)

    def count(tree):
        if "weight" in tree:
            return 1
        return 1 + count(tree["left"]) + count(tree["right"])

    used = count(result) if type(result) is dict else n_nodes
    score = {"nodes": used, "visits": n_nodes, "rays": n_rays, "retries": retries}
    if isinstance(result, tuple):
        return {"status": "witness", "point": list(primitive(result)), "work": score}
    if result is None:
        return {"status": "unresolved", "work": score}
    return {"status": "proved", "tree": result, "work": score}


def vertices(tree, n):
    if "weight" in tree:
        return {unit(n, k) for k in range(n)}
    i, j, a, b = tree["ray"]
    lhs = {primitive(lift(pt, i, j, a, b)) for pt in vertices(tree["left"], n)}
    rhs = {primitive(lift(pt, j, i, b, a)) for pt in vertices(tree["right"], n)}
    return lhs | rhs
