"""Rational inner and outer tests for implicit balances on positive boxes.

For each row, both monomials are evaluated at the same point. An outer
bound uses Bernstein control ratios after multiplying through by a common
positive monomial. Actual evaluations give the inner bound by continuity.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

from .enclose_family import Band
from .rational_box import axis


@dataclass(frozen=True)
class Limits:
    lower: tuple
    upper: tuple

    def at(self, t):
        return Band(
            min(t * a + (1 - t) * b for a, b in self.lower),
            max(t * a + (1 - t) * b for a, b in self.upper),
        )


@lru_cache(maxsize=32768)
def extent(n, span):
    x, y = span.lo**n, span.hi**n
    return Band(min(x, y), max(x, y))


@lru_cache(maxsize=32768)
def rectangle(p, box):
    factors = [extent(n, r) for n, r in zip(p, box, strict=True)]
    return Band(prod(x.lo for x in factors), prod(x.hi for x in factors))


def coarse(p, q, box):
    a, b = rectangle(p, box), rectangle(q, box)
    return Limits(((a.lo, b.lo),), ((a.hi, b.hi),))


@lru_cache(maxsize=16384)
def crossed(p, q, r, pieces):
    s = -min(p, q)
    d = max(p, q) + s
    control = []
    points = []
    step = (r.hi - r.lo) / pieces
    for j in range(pieces):
        x = r.lo + j * step
        y = x + step
        controls = zip(*(axis(d, x, y, n) for n in (p + s, q + s, s)), strict=True)
        control.extend((a / c, b / c) for a, b, c in controls)
        points.append((x**p, x**q))
    points.append((r.hi**p, r.hi**q))
    return tuple(set(control)), tuple(points)


def frontier(pairs, reverse):
    best = None
    for a, b in sorted(pairs, reverse=reverse):
        if best is None or (b > best if reverse else b < best):
            best = b
            yield a, b


def compile_box(p, q, box, pieces):
    shared = [r.lo != r.hi and a * b < 0 for a, b, r in zip(p, q, box, strict=True)]
    if not any(shared):
        row = coarse(p, q, box)
        return row, row
    # Only variables moving the monomials in opposite directions need
    # elevation. All other coordinates attain both extremes at one corner.
    axes = []
    rest = []
    for a, b, r, opposed in zip(p, q, box, shared, strict=True):
        if opposed:
            axes.append(crossed(a, b, r, pieces))
        else:
            rest.append((extent(a, r), extent(b, r)))
    lo = tuple(prod((pair[i].lo for pair in rest), start=Q(1)) for i in range(2))
    hi = tuple(prod((pair[i].hi for pair in rest), start=Q(1)) for i in range(2))

    def limits(i):
        if prod(len(a[i]) for a in axes) > 2048:
            raise ValueError("Слишком много совместных коэффициентов, уменьшите pieces")
        pairs = {
            (prod(x for x, _ in v), prod(y for _, y in v)) for v in product(*(a[i] for a in axes))
        }
        return Limits(
            tuple((a * lo[0], b * lo[1]) for a, b in frontier(pairs, False)),
            tuple((a * hi[0], b * hi[1]) for a, b in frontier(pairs, True)),
        )

    return limits(0), limits(1)


def restrict(regions, lower, upper):
    """Keep theta where some lower line is at most some upper line.

    The forbidden set is a single open interval (possibly unbounded).
    Endpoints of the simplex are not valid ternary supports.
    """
    left, right = Q(0), Q(1)
    for a, b in lower:
        for c, d in upper:
            if a <= c and b <= d:
                return regions
            if b <= d:
                left = max(left, (d - b) / (a - c + d - b))
            elif a <= c:
                right = min(right, (b - d) / (c - a + b - d))
            if left >= right:
                return regions
    if not left and right == 1:
        return ()
    out = []
    for r in regions:
        if r.hi <= left or r.lo >= right:
            out.append(r)
            continue
        if r.lo <= left and left:
            out.append(Band(r.lo, left))
        if r.hi >= right and right < 1:
            out.append(Band(right, r.hi))
    return tuple(out)


def intersect(rows, regions, start=0):
    for i in range(start, len(rows)):
        a = rows[i]
        for j in range(i):
            b = rows[j]
            regions = restrict(regions, a.lower, b.upper)
            if regions:
                regions = restrict(regions, b.lower, a.upper)
            if not regions:
                return ()
    return regions


def level(rows, t):
    ranges = [r.at(t) for r in rows]
    return Band(max(v.lo for v in ranges), min(v.hi for v in ranges))


def coefficients(rows, regions):
    """Bounds on theta/s and (1-theta)/s. Each ratio is monotone on
    every positive affine line, also after pointwise minima and maxima.
    """
    left, right = regions[0].lo, regions[-1].hi
    a, b = level(rows, left), level(rows, right)
    return (Band(left / a.hi, right / b.lo), Band((1 - right) / b.hi, (1 - left) / a.lo))


def simple(interval, strict=False):
    for n in (1, 4, 16, 64, 256, 1024):
        value = interval.mid.limit_denominator(n)
        if interval.contains(value) and (not strict or 0 < value < 1):
            return value
    return interval.mid


def witness(rows, regions):
    t = simple(max(regions, key=lambda r: r.hi - r.lo), True)
    s = simple(level(rows, t))
    if s <= 0 or not 0 < t < 1 or not all(r.at(t).contains(s) for r in rows):
        raise ArithmeticError("Ошибка построения общей точки")
    return {"theta": str(t), "level": str(s), "coefficients": [str(t / s), str((1 - t) / s)]}
