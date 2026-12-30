"""Ewald split and interval integral rules for massless torus vacuum energies."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, prod

from .casimir_shells import PI, check, polynomial, prefactor, spectrum, upper
from .evolve_model import exp_box, outward, point
from .vacuum_series import Box

UNIT = 10**40
TINY = 10**98
R = Q("1/10")
ZERO = point(Q(0))
ONE = point(Q(1))


def inv(a):
    check(a.lo > 0)
    return Box(1 / a.hi, 1 / a.lo)


def continued(a, z, terms):
    """Bound F_a(z) by iterating the positive Stieltjes fraction backwards."""
    h = Box(Q(0), Q(1))
    check(a > 0 and z.lo > 0 and terms >= 0)
    q = inv(z)
    for j in range(terms - 1, -1, -1):
        t = a + j // 2 if not j % 2 else Q((j + 1) // 2)
        h = outward(inv(ONE + (q * h).scale(t)), UNIT)
    return h


@lru_cache(maxsize=128)
def decay(m):
    if not m:
        return ONE
    if m == 1:
        a = Box(exp_box(PI.lo / 4).lo, exp_box(PI.hi / 4).hi)
        return outward(inv(a).power(4), TINY)
    return outward(decay(m - 1) * decay(1), TINY)


@lru_cache(maxsize=2048)
def integrals(start, m, degree, depth):
    """I_v(πm) from incomplete gamma recurrence, for v=start,...,start+degree."""
    check(start >= -2 and 1 <= m <= 96 and 0 <= degree <= 16 and 2 * start == int(2 * start))
    if degree < 16:
        return integrals(start, m, 16, depth)[: degree + 1]
    z = PI.scale(m)
    e = decay(m)
    q = outward(inv(z), UNIT)
    v = Q("0.5") if start.denominator == 2 else Q(1)
    value = outward(e * q * (ONE if v == 1 else continued(1 - v, z, depth)), TINY)
    vals = {v: value}
    while v < start + degree:
        value = outward((e + value.scale(v)) * q, TINY)
        v += 1
        vals[v] = value
    if start <= 0:
        check(start.denominator == 1)
        for k in range(0, int(start) - 1, -1):
            vals[k] = outward(e * q * continued(Q(1 - k), z, depth), TINY)
    return tuple(vals[start + i] for i in range(degree + 1))


@lru_cache(maxsize=128)
def radial(d, cut, depth, dual, degree):
    if degree < 16:
        return radial(d, cut, depth, dual, 16)
    start = Q(-2) if dual else Q(d + 4, 2)
    return tuple(
        tuple(
            outward(w * PI.power(j), TINY) for j, w in enumerate(integrals(start, m, degree, depth))
        )
        for m in range(1, cut + 1)
    )


@lru_cache(maxsize=6144)
def moment(d, cut, depth, dual, parts):
    """Symmetric monomial coefficient in the power sums of radius logs."""
    k = sum(parts)
    data = radial(d, cut, depth, dual, k)
    copies = prod(factorial(u) for u in Counter(parts).values())
    scale = Q(2**k, copies * prod(factorial(u) for u in parts))
    value = ZERO
    for j, series in polynomial(d, cut, parts):
        for m, co in enumerate(series[1:]):
            if co:
                value += data[m][j].scale(co)
    return outward(value.scale(scale), UNIT)


@lru_cache(maxsize=4096)
def coefficient(d, cut, depth, parts):
    """Constant-independent coefficients in the conventional Poisson subtraction."""
    check(parts and tuple(sorted(parts)) == parts)
    k = sum(parts)
    v = moment(d, cut, depth, True, parts).scale((-1) ** k)
    ones = parts.count(1)
    for j in range(ones + 1):
        v += moment(d, cut, depth, False, parts[j:]).scale(Q(1, factorial(j)))
    if ones == k:
        v -= point(Q(2, (d + 4) * factorial(k)))
    return outward(v * inv(PI.power(4)).scale(Q(-1, 32)), UNIT)


def bounds(d, cut):
    """Absolute Taylor–Fourier norms at R=0.1 for the full sum and omitted lattice."""
    check(1 <= d <= 16 and 24 <= cut <= 96)
    finite, rest = spectrum(d, 48)
    s = (d + 5) // 2
    full = upper(prefactor(d).hi * 9 * Q(4, 3) ** s * (finite.hi + rest))
    j = cut + 1
    # At squared radius m the Ewald weight for u≥1 is at most exp(-2 m u).
    # Integrate with u^(s-1) ≤ exp((s-1)(u-1)). Then sum a geometric bound.
    power = (d + 1) // 2
    check(2 * j - s + 1 >= 1 and 2 * (j + 1) ** power <= 7 * j**power)
    tail = upper(Q(20 * 3**d * j**power, 32 * 3**4 * 7**j), TINY)
    return full, tail
