"""Exact projection of shared multiplicative calibrations onto a law coefficient."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod

from .scaling_laws import require


@dataclass(frozen=True)
class System:
    name: str
    part: str
    scale: tuple
    rows: tuple


def line(y, b, w, k, n):
    # A-B*z = (p-q*z)/r. Keep a common positive denominator,
    # comparing the linear forms by integer cross multiplication.
    a = y**k / w
    if not n:
        return a.numerator, 0, a.denominator
    u = (b / y) ** n
    return a.numerator * u.denominator, a.numerator * u.numerator, a.denominator * u.denominator


def extreme(lines, z, lower):
    p, q = z.numerator, z.denominator
    if lower:
        idx, num, den = -1, 0, 1
    else:
        a, b, den = lines[0]
        idx, num = 0, a * q - b * p
    for j, (a, b, c) in enumerate(lines):
        v = a * q - b * p
        diff = v * den - num * c
        if (lower and diff > 0) or (not lower and diff < 0):
            idx, num, den = j, v, c
    return idx, Q(num, den * q)


def restrict(lo, hi, low, high, cut):
    i, j = cut
    require(type(i) is int and type(j) is int and -1 <= i < len(low) and 0 <= j < len(high))
    a, b, r = low[i] if i >= 0 else (0, 0, 1)
    c, d, s = high[j]
    p = a * s - c * r
    q = b * s - d * r
    # p ≤ q*z
    if q > 0:
        lo = max(lo, Q(p, q))
    elif q < 0:
        hi = min(hi, Q(p, q))
    elif p > 0:
        return Q(1), Q(0)
    return lo, hi


def section(low, high, lo, hi, saved=None):
    """At most two retained row pairs prove a final interval or its emptiness."""
    if saved is not None:
        require(isinstance(saved, list) and len(saved) <= 2)
        for pair in saved:
            lo, hi = restrict(lo, hi, low, high, pair)
        if lo <= hi:
            for z in (lo, hi):
                require(
                    extreme(low, z, True)[1] <= extreme(high, z, False)[1], "Не доказана проекция"
                )
        return lo, hi, saved
    cuts = {}
    while lo <= hi:
        for z in (lo, hi):
            i, l = extreme(low, z, True)
            j, h = extreme(high, z, False)
            if l > h:
                pair = [i, j]
                a, b = restrict(lo, hi, low, high, pair)
                if a > lo and b < hi:
                    return a, b, [pair]
                if a == lo and b == hi:
                    raise ArithmeticError("Не удаётся сузить отрезок")
                cuts["left" if a > lo else "right"] = pair
                lo, hi = a, b
                break
        else:
            break
    return lo, hi, list(cuts.values())


def axes(law, system, factor):
    low, high = [], []
    for row in system.rows:
        (b, u), (d, v) = law.corners(row)
        low.append(line(row.y[0] / factor, d, v, law.k, law.n))
        high.append(line(row.y[1] * factor, b, u, law.k, law.n))
    return low, high


def scale_range(law, scale):
    if not law.n:
        return Q(1), Q(1)
    a, b = scale[law.base]
    u, v = scale[-1]
    return (a / v) ** law.n, (b / u) ** law.n


def powered(law, scale, z, value, upper):
    """One endpoint of C^n (C for a pure power), without algebraic numbers."""
    if not value:
        return Q(0)
    k, n = law.k, law.n or 1
    axis = law.base
    a = law.powers[axis] if law.n else 0
    other = prod(
        pair[0 if (e >= 0) == upper else 1] ** e
        for i, (pair, e) in enumerate(zip(scale[:-1], law.powers, strict=True))
        if i != axis and e
    )
    d0, d1 = scale[-1]
    u, v = d0**n, d1**n
    if law.n:
        b0, b1 = scale[axis]
        u = max(u, b0**n / z)
        v = min(v, b1**n / z)
    require(u <= v)
    t = v if (k >= a) == upper else u
    return (value / other) ** n * t ** (k - a) / z**a


def project(law, system, factor, saved=None):
    low, high = axes(law, system, factor)
    a, b = scale_range(law, system.scale)
    end = law.n or 1

    def band(l, h, power=False):
        if power:
            return None if l > h else (l**end, h**end)
        return None if l > h else (l, h)

    nominal = band(extreme(low, Q(1), True)[1], extreme(high, Q(1), False)[1], True)

    def bounds(u, v):
        # For the relaxed row-wise model every lower endpoint is attained
        # at the same calibration corner. Likewise for every upper endpoint.
        l = extreme(low, v, True)[1]
        h = extreme(high, u, False)[1]
        if h < 0:
            return None
        return band(powered(law, system.scale, v, l, False), powered(law, system.scale, u, h, True))

    independent = bounds(a, b)
    u, v, cuts = section(low, high, a, b, saved)
    shared = bounds(u, v) if u <= v else None
    require(u > v or shared is not None)
    for x, y in ((nominal, shared), (shared, independent)):
        if x is not None and (y is None or y[0] > x[0] or y[1] < x[1]):
            raise ArithmeticError("Нарушено вложение областей")
    return (nominal, shared, independent), cuts
