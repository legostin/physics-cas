"""Rigorous mass boxes for a finite sum of equal translates of an exponential.

The Taylor coefficient of order k is a sum of walks of length k in Z².
Keep a separate power of t for every entry so that an exactly rank-one
leading matrix can be resolved even on an interval reaching t → 0.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial

from .shield_modes import check


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        check(self.lo <= self.hi)

    def record(self):
        return [str(self.lo), str(self.hi)]

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Box(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        z = [a * b for a, b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Box(min(z), max(z))

    def scale(self, a):
        x, y = self.lo * a, self.hi * a
        return Box(min(x, y), max(x, y))

    def absolute(self):
        a, b = abs(self.lo), abs(self.hi)
        return Box(min(a, b) if self.lo * self.hi > 0 else Q(0), max(a, b))

    def power(self, k):
        check(k >= 0 and self.lo >= 0)
        return Box(self.lo**k, self.hi**k)


@lru_cache(maxsize=2048)
def walks(group, k):
    """Filtered second moments of all length-k walks with i steps on axis U."""
    out = []
    for i in range(k + 1):
        j = k - i
        w = [0, 0, 0]
        for x, y in product(range(-i, i + 1, 2), range(-j, j + 1, 2)):
            # Pair opposite frequencies. The constant has zero Hessian.
            if (x > 0 or x == 0 and y > 0) and group.survives((x, y)):
                count = 2 * comb(i, (x + i) // 2) * comb(j, (y + j) // 2) * comb(k, i)
                u, v = x + y, y - x
                w[0] += count * u**2
                w[1] += count * u * v
                w[2] += count * v**2
        if any(w):
            out.append((i, j, tuple(w)))
    return tuple(out)


def orders(terms, L):
    # Peel one extra power of t from any missing entry. The determinant
    # uses the smaller of the two total powers, even if B vanishes.
    return [int(not any(w[i] for _, _, w in terms[L])) for i in range(3)]


def truncate(terms, L, positive, x, t):
    """Minus the angular Hessian in the original field frame times L!/t^L."""
    powers = orders(terms, L)
    values = [Box(Q(0), Q(0))] * 3
    for k, rows in terms.items():
        for i, j, w in rows:
            m, n = (i, j) if positive else (j, i)
            coeff = x.power(m).scale(Q((-1) ** n * factorial(L), factorial(k)))
            for h, c in enumerate(w):
                if c:
                    values[h] += coeff.scale(c) * t.power(k - L - powers[h])
    # At order k there are 4^k walks with each |w_i w_j| ≤ k².
    # Successive majorants have ratio 4*t*(k+1)/k², decreasing in k.
    n = max(terms) + 1
    check(n >= L + 2 and 8 * t.hi * (n + 1) <= n**2)
    first = Q(4**n * n**2 * factorial(L), factorial(n))
    errors = [2 * first * t.hi ** (n - L - h) for h in powers]
    return powers, [v + Box(-e, e) for v, e in zip(values, errors, strict=True)], errors


def compare(powers, values, t, demand):
    pa, pb, pc = powers
    a, b, c = values
    d = min(pa + pc, 2 * pb)
    h = a * c * t.power(pa + pc - d) - b.absolute().power(2) * t.power(2 * pb - d)
    A, B, C = (u * t.power(k) for k, u in zip(powers, values, strict=True))
    gap = (A - C).absolute()
    base = {
        "det_order": d,
        "det_scaled": h.record(),
        "diagonal_gap": gap.record(),
    }
    if h.hi < 0:
        return base | {"test": "saddle"}
    if h.lo <= 0:
        return base | {"test": "open"}
    # An overall negative sign on the exponential gives M itself. When
    # both diagonal entries are negative the positive sign is needed.
    check(a.lo > 0 or a.hi < 0)
    base["sign"] = -1 if a.lo > 0 else 1
    det = h * t.power(d)
    trace = (A + C).absolute()
    # λmax ≥ max(|A|, |C|) and λmax ≤ |A+C| up to the overall sign.
    top = max(A.absolute().lo, C.absolute().lo)
    base["frequency_ratio_sq_min"] = str(max(Q(1), top**2 / det.hi))
    if gap.lo:
        base["diagonal_response_max"] = str(min(Q(1), 2 * B.absolute().hi / gap.lo))
        if pb >= d:
            # |m| r² ≤ 2 |B| trace² / (|A-C| det), r = ωfast / ωslow.
            base["diagonal_times_ratio_sq_max"] = str(
                2 * b.absolute().hi * t.hi ** (pb - d) * trace.hi**2 / (gap.lo * h.lo)
            )
    if demand is None:
        return base | {"test": "stable"}
    excess = det.scale(4 * (demand**2 - 1)) - gap.power(2)
    test = "clock" if excess.lo > 0 else "passes" if excess.hi <= 0 else "open"
    return base | {"excess": excess.record(), "test": test}


def leading(terms, L, positive, x, demand):
    """Leading prediction for any function with nonzero Lth Taylor coefficient."""
    a, b, c = (sum(w[i] for _, _, w in terms[L]) for i in range(3))
    # All terms are unsigned positive semidefinite before weighting by
    # the two slopes. A common null direction survives every reweighting.
    if a * c == b * b:
        return "singular"
    zero = Box(Q(0), Q(0))
    p, v, _ = truncate(terms, L, positive, x, zero)
    z = [zero if h else u for h, u in zip(p, v, strict=True)]
    return compare([0, 0, 0], z, zero, demand)["test"]


def enclose(group, L, interval, limit, demand, extra=4):
    positive = interval.lo > 0
    s = interval.absolute()
    check(s.lo > 1 and limit > 0 and type(extra) is int and 1 <= extra <= 12)
    t = Box(Q(0), (s.hi + 1) * limit**2)
    check(t.hi <= 1)
    while 8 * t.hi * (L + extra + 2) > (L + extra + 1) ** 2:
        extra += 1
    terms = {k: walks(group, k) for k in range(L, L + extra + 1)}
    check(terms[L] and all(not walks(group, k) for k in range(1, L)))
    bound = Box((s.lo - 1) / (s.lo + 1), (s.hi - 1) / (s.hi + 1))
    leaves = []

    def branch(x, depth):
        p, v, _e = truncate(terms, L, positive, x, t)
        decision = compare(p, v, t, demand)
        jet = leading(terms, L, positive, x, demand)
        if depth and x.lo < x.hi and "open" in (decision["test"], jet):
            mid = (x.lo + x.hi) / 2
            branch(Box(x.lo, mid), depth - 1)
            branch(Box(mid, x.hi), depth - 1)
        else:
            leaves.append(
                {
                    "x": x.record(),
                    "scaled": [z.record() for z in v],
                    "leading": jet,
                }
                | decision
            )

    branch(bound, 5)
    powers, _, errors = truncate(terms, L, positive, bound, t)
    return {
        "start": L,
        "last": max(terms),
        "t_upper": str(t.hi),
        "x": bound.record(),
        "powers": powers,
        "tail": list(map(str, errors)),
        "walks": [[i, j, *v] for rows in terms.values() for i, j, v in rows],
        "cells": leaves,
    }
