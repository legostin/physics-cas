"""Exact finite theta series for counting KK channels and resonances.

A digit block holds one coefficient. Its width exceeds the number of tuples
at any degree, even before truncation. Only integer arithmetic is used.
"""

from decimal import Decimal, Inexact, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, isqrt

from .casimir_shells import check

MAXCUT = 90_000


@lru_cache(maxsize=8)
def exact(n, cut):
    """Counts with squared norm at most j, j = 0,...,cut."""
    check(type(n) is int and type(cut) is int and 0 <= n <= 20 and 0 <= cut <= MAXCUT)
    if not n or not cut:
        return (1,) * (cut + 1)
    h = isqrt(cut)
    width = len(str((2 * h + 1) ** n))
    unit = (cut + 1) * width
    data = ["0" * width] * (cut + 1)
    for i in range(h + 1):
        data[i * i] = str(2 if i else 1).zfill(width)
    with localcontext() as ctx:
        ctx.prec = 2 * unit + 10
        ctx.Emax = 3 * unit + 100
        ctx.traps[Inexact] = True
        x = Decimal("".join(reversed(data)))

        def product(a, b):
            return Decimal(format(a * b, "f")[-unit:])

        def power(k):
            if k == 1:
                return x
            half = power(k // 2)
            square = product(half, half)
            if k % 2:
                return product(x, square)
            return square

        vals = format(power(n), "f").zfill(unit)
    out = []
    c = 0
    for j in range(unit, 0, -width):
        c += int(vals[j - width : j])
        out.append(c)
    return tuple(out)


def ball(n, cut, r, *, closed):
    check(r >= 0 and type(r) in (int, Q))
    k = floor(r * r) if closed else ceil(r * r) - 1
    if k < 0:
        return 0
    check(k <= cut)
    return exact(n, cut)[k]


def pairs(n, cut, r):
    if not r or not n:
        return 1
    return (ball(n, cut, r, closed=True) + 1) // 2


def shell(n, cut, a, b, *, closed):
    if b < a or not n:
        return 0
    check(0 < a)
    return max(0, ball(n, cut, b, closed=closed) - ball(n, cut, a, closed=not closed))
