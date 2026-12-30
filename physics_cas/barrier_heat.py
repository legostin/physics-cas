"""Five-dimensional half-shifted winding sums in the twist-four example.

The small-time half is Poisson transformed, including the tilted 2D block.
We insert the eighth normal derivative before doing the heat integral.
All metrics and their first two derivatives use the same quadrature.
These are floating-point approximations, not interval certificates.
"""

from functools import lru_cache
from math import gamma, pi

import numpy as np

from .second_order import lift

SPLIT = pi / 240**2
GAMMA = gamma(5.5)


def metric(lengths, shear, dual):
    u, v, f, w, z = lengths
    if dual:
        return u**-2, v**-2, (1 + shear**2) / f**2, -2 * shear / (f * w), w**-2, z**-2
    return u**2, v**2, f**2, 2 * shear * f * w, (1 + shear**2) * w**2, z**2


@lru_cache(maxsize=12)
def quadrature(order, dual, span):
    x, weights = np.polynomial.legendre.leggauss(order)
    t = SPLIT * np.exp((x + (-1 if dual else 1)) * (span / 2))
    arg = pi**2 / t if dual else t
    mass = (pi / t) ** 2.5 if dual else 1.0
    return arg, weights * (span / 2) * t**5.5 * mass / GAMMA, t


@lru_cache(maxsize=4)
def indices(dual, wide):
    """One half by sign symmetry for each of the four independent blocks."""
    k = int(wide)
    if dual:
        # Poisson phases (-1)^(t+s), with lengths in the reciprocal metric.
        j = np.arange(0, 13 + 4 * k)
        weights = np.where(j % 2, -2.0, 2.0)
        weights[0] = 1.0
        b = 6 + 2 * k
        t, r = np.mgrid[0 : 61 + 20 * k, -b : b + 1]
        s = r - (5 * t + 3) // 6
        a, c = t.ravel(), (6 * s + 5 * t).ravel() / 6
        signs = np.where((t + s).ravel() % 2, -1.0, 1.0) * np.where(a == 0, 1.0, 2.0)
    else:
        j = np.arange(0.5, 21 + 6 * k)
        weights = np.full_like(j, 2.0)
        b = 3 + k
        h, r = np.mgrid[0 : 29 + 9 * k, -b : b + 1]
        s = 2 * h + 1
        t = 2 * (r + (5 * s) // 12) + 1
        a, c = (6 * t - 5 * s).ravel() / 12, s.ravel() / 2
        signs = np.full_like(a, 2.0)
    pairs = np.column_stack((a * a, a * c, c * c))
    outer = (pairs[:, :, None] * pairs[:, None, :]).reshape(-1, 9)
    return j * j, weights, pairs, outer, signs


def wall_polynomial(x):
    """P(x) = H_8(sqrt(x)) in the physicists' convention."""
    return (
        (((256 * x - 3584) * x + 13440) * x - 13440) * x + 1680,
        ((1024 * x - 10752) * x + 26880) * x - 13440,
        (3072 * x - 21504) * x + 26880,
    )


def product(left, right):
    """Pointwise product of two tables of values, gradients and Hessians."""
    a, u, h = left
    b, v, k = right
    cross = u[:, :, None] * v[:, None, :]
    return (
        a * b,
        a[:, None] * v + b[:, None] * u,
        (a[:, None, None] * k + b[:, None, None] * h + cross + cross.transpose(0, 2, 1)),
    )


def combine(q, order, dual, span, wide):
    """Integrate in six metric coefficients, pull back to the fields once."""
    t, weight, physical = quadrature(order, dual, span)
    j2, sign, pair, outer, pair_sign = indices(dual, wide)
    values = np.array([x.value for x in q])
    arg = t[:, None] * j2
    x = arg * values[5]
    zn = np.exp(-x) * sign

    # A one-dimensional sum and a tilted two-dimensional sum are independent.
    def single(i, a, b, c):
        g, h = np.zeros((order, 6)), np.zeros((order, 6, 6))
        g[:, i] = np.sum(b * arg, axis=1)
        h[:, i, i] = np.sum(c * arg * arg, axis=1)
        return np.sum(a, axis=1), g, h

    ps = np.exp(-t[:, None] * (pair @ values[2:5])) * pair_sign
    g, h = np.zeros((order, 6)), np.zeros((order, 6, 6))
    g[:, 2:5] = (ps @ pair) * (-t[:, None])
    h[:, 2:5, 2:5] = ((ps @ outer) * (t[:, None] ** 2)).reshape(order, 3, 3)
    base = (ps.sum(axis=1), g, h)
    for i in (0, 1):
        term = sign * np.exp(-arg * values[i])
        base = product(base, single(i, term, -term, term))

    def integrate(final, w, zero=0.0):
        v, d, h = product(base, final)
        return lift(q, w @ v + zero, w @ d, (w @ h.reshape(order, 36)).reshape(6, 6))

    # In log(t) the small-time reciprocal zero mode has density pi^(5/2) t^3.
    zero = pi**2.5 * (SPLIT * np.exp(-span)) ** 3 / (3 * GAMMA) if dual else 0.0
    value = integrate(single(5, zn, -zn, zn), weight, zero)
    if dual:
        # The normal momentum (2 pi k/Z)^8 contributes Z^-8 below.
        a = zn * j2**4
        wave = integrate(single(5, a, -a, a), weight * (2 * pi) ** 8 / physical)
    else:
        p, dp, ddp = wall_polynomial(x)
        wave = integrate(
            single(5, zn * p, zn * (dp - p), zn * (p - 2 * dp + ddp)), weight * physical**3
        )
    return value, wave


def evaluate(lengths, shear, order=48, *, span=6.0, wide=False):
    """Return sum r^-11 and (8/9)/Z times the eighth normal derivative of sum r^-9."""
    # Bounds on the field patch are numerical safeguards for the finite grids.
    if (
        not all(
            a <= x.value <= b
            for x, a, b in zip(
                lengths, (145, 98, 1020, 72, 159), (246, 170, 1560, 130, 259), strict=True
            )
        )
        or abs(shear.value) > 0.025
    ):
        raise ValueError("Точка вне области расчёта тета-суммы")
    u, v, f, w, z = lengths
    volume = u * v * f * w * z
    hi, hi8 = combine(metric(lengths, shear, False), order, False, span, wide)
    lo, lo8 = combine(metric(lengths, shear, True), order, True, span, wide)
    return hi + lo / volume, (hi8 + lo8 / (z**8 * volume)) * 4 / z
