"""Exact signs of forms by subdivision of the nonnegative orthant."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, lcm, prod


def unit(n, i, d=1):
    return tuple(d if k == i else 0 for k in range(n))


def lift(pt, i, j, a, b):
    """Old coordinates when column j is replaced by a e_i + b e_j."""
    v = list(pt)
    v[i] += a * v[j]
    v[j] *= b
    return tuple(v)


def value(poly, point):
    return sum(c * prod(x**p for x, p in zip(point, m, strict=True)) for m, c in poly.items())


def substitute(poly, i, j, a, b):
    out = {}
    for m, c in poly.items():
        e = list(m)
        base = c * b ** m[j]
        for k in range(m[i] + 1):
            e[i], e[j] = m[i] - k, m[j] + k
            key = tuple(e)
            out[key] = out.get(key, 0) + base * comb(m[i], k) * a**k
    return {m: c for m, c in out.items() if c}


@lru_cache(maxsize=10)
def rays(order):
    return sorted(
        ((a, b) for a in range(1, order + 1) for b in range(1, order + 1) if gcd(a, b) == 1),
        key=lambda z: (sum(z), *z),
    )


def search(p, n, d, strict, depth, order, budget):
    scale = lcm(*(c.denominator for c in p.values()))
    base = {m: int(c * scale) for m, c in p.items()}
    count = 0
    probes = 0

    def node(poly, left):
        nonlocal count, probes
        count += 1
        for i in range(n):
            if poly.get(unit(n, i, d), 0) < int(strict):
                return unit(n, i)
        mixed = [m for m, c in poly.items() if c < 0]
        if not mixed:
            return {"leaf": True}
        if sum(poly.values()) < int(strict):
            return (1,) * n
        if not left:
            return None
        best = None
        pairs = sorted(
            {pair for m in mixed for pair in combinations((k for k, t in enumerate(m) if t), 2)}
        )
        for a, b in rays(order):
            for i, j in pairs:
                if probes >= budget:
                    break
                probes += 1
                lhs = substitute(poly, i, j, a, b)
                if lhs.get(unit(n, j, d), 0) < int(strict):
                    return lift(unit(n, j), i, j, a, b)
                rhs = substitute(poly, j, i, b, a)
                neg = [sum(v < 0 for v in f.values()) for f in (lhs, rhs)]
                rank = (sum(neg), min(neg), a + b, i, j, a, b)
                if best is None or rank < best[0]:
                    best = (rank, lhs, rhs)
            if probes >= budget or best[0][0] == 0:
                break
        if best is None:
            return None
        (_, _, _, i, j, a, b), lhs, rhs = best
        u = node(lhs, left - 1)
        if isinstance(u, tuple):
            return lift(u, i, j, a, b)
        v = node(rhs, left - 1)
        if isinstance(v, tuple):
            return lift(v, j, i, b, a)
        if u is None or v is None:
            return None
        return {"ray": [i, j, a, b], "left": u, "right": v}

    tree = node(base, depth)
    log = {"nodes": count, "probes": probes}
    if tree is None:
        return {"status": "unresolved", "work": log}
    if isinstance(tree, tuple):
        g = gcd(*tree)
        pt = [x // g for x in tree]
        return {"status": "counterexample", "point": pt, "value": str(Q(value(p, pt))), "work": log}
    return {"status": "proved", "tree": tree, "work": log}
