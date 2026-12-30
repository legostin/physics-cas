"""Normalized Fourier responses to shape and volume on a translated family of subtori."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial

from .casimir_shells import check
from .evolve_model import outward, point
from .tension_ewald import UNIT, ZERO, R, bounds, coefficient
from .torus_masks import powers
from .vacuum_series import Box


def modes(group, limit):
    for d in range(1, limit + 1):
        for x in range(d + 1):
            y = d - x
            for v in (y, -y) if x and y else (y,):
                if group.survives((x, v)):
                    yield x, v


@lru_cache(maxsize=4096)
def character(group, mask, u, v):
    """Accept masks with integral restricted character sums."""
    n = group.order
    p = powers(n)
    nodes = group.nodes()
    values = [p[int((u * nodes[i][0] + v * nodes[i][1]) * n) % n] for i in mask]
    a = tuple(map(sum, zip(*values, strict=True)))
    check(not any(a[1:]), "Нужны целые суммы характеров для выбранных подмножеств")
    return a[0]


def count(k, u, v):
    return comb(k, (k + u + v) // 2) * comb(k, (k + u - v) // 2)


@lru_cache(maxsize=512)
def trace(group, mask, k):
    out = {}
    for u in range(-k, k + 1):
        h = k - abs(u)
        for v in range(-h, h + 1, 2):
            t = count(k, u, v) * character(group, mask, u, v)
            if t:
                out[u, v] = t
    return out


def partitions(k, lo=1):
    if not k:
        yield ()
    for m in range(lo, k + 1):
        for r in partitions(k - m, m):
            yield (m, *r)


@lru_cache(maxsize=3000)
def factors(group, mask, parts):
    if not parts:
        return {(0, 0): 1}
    if len(parts) == 1:
        return trace(group, mask, parts[0])
    left = factors(group, mask, parts[:-1])
    right = trace(group, mask, parts[-1])
    out = defaultdict(int)
    for (a, b), x in left.items():
        for (u, v), y in right.items():
            out[a + u, b + v] += x * y
    return {w: h for w, h in out.items() if h}


@lru_cache(maxsize=40)
def expansion(group, mask, order, limit, cut, depth):
    """The averaged exponential coefficient has no extra factor of two."""
    wanted = tuple(modes(group, limit))
    degrees = {w: abs(w[0]) + abs(w[1]) for w in wanted}
    output = defaultdict(lambda: ZERO)
    for k in range(1, order + 1):
        opt = [w for w in wanted if degrees[w] <= k and (k - degrees[w]) % 2 == 0]
        if not opt:
            continue
        for parts in partitions(k):
            a = factors(group, mask, parts)
            if not any(a.get(w, 0) for w in opt):
                continue
            c = coefficient(len(mask), cut, depth, parts)
            for w in opt:
                x = a.get(w, 0)
                if x:
                    output[w, k] += c.scale(x)
    return tuple((w, tuple(output[w, k] for k in range(degrees[w], order + 1, 2))) for w in wanted)


def normalize(w, series, top, full, tail):
    u, v = w
    p = abs(u) + abs(v)
    next_order = p + 2 * len(series)
    factor = factorial(abs(u)) * factorial(abs(v))
    terms = tuple(x.scale(factor) for x in series)
    value = terms[0]
    for j, t in enumerate(terms[1:], 1):
        value += t * Box(Q(0), (top / 4) ** (2 * j))
    scale = factor * (4 / R) ** p
    lattice = tail * scale
    residue = full * scale * (top / R) ** (next_order - p)
    err = lattice + residue
    return terms, lattice, residue, outward(value + Box(-err, err), UNIT)


def sector(group, mask, order, limit, cut, depth, top):
    full, tail = bounds(len(mask), cut)
    return {
        w: normalize(w, s, top, full, tail)
        for w, s in expansion(group, mask, order, limit, cut, depth)
    }


def tension(w, sign, order, top):
    u, v = w
    p = abs(u) + abs(v)
    v0 = sign**p * (-1) ** abs(v)
    terms = tuple(point(Q(v0 * count(k, u, v), factorial(k))) for k in range(p, order + 1, 2))
    # exp of a single signed cosine difference has Fourier norm ≤ exp(R).
    return normalize(w, terms, top, Q(2), Q(0))
