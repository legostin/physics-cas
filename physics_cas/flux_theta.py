"""Validated logarithmic trapezoidal rule for the five winding directions.

The split between the direct and reciprocal lattices is exact at each
node. For the analytic estimates beyond the retained nodes, including
the nonzero Fourier harmonics of the trapezoidal rule, see study 108.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt, prod

from .box_jet import ONE, UNIT, ZERO, Jet, exact, pi
from .casimir_shells import check

LENGTH = 240
CUT = 256
LAST = 84
H = Q(1, 10)
ALIAS = Q(1, 10**23)
TAIL = Q(1, 10**30)


def limit(c):
    """q ≥ 0.9 Σ c_i k_i² in each block for all integer arguments."""
    check(c.lo > 0)
    return isqrt((CUT * 10 * ONE) // (9 * c.lo))


def block(coeffs, terms):
    """Second jet of Σ weight exp(-c·monomial) via moments."""
    size = len(coeffs)
    val = ZERO
    linear = [ZERO] * size
    pairs = list(combinations_with_replacement(range(size), 2))
    quad = {(i, j): ZERO for i, j in pairs}
    a = [c.value for c in coeffs]
    for weight, row in terms:
        q = sum((x * b for x, b in zip(a, row, strict=True)), ZERO)
        if q.lo > CUT * ONE:
            continue
        f = q.exp_negative() * weight
        val += f
        for i, b in enumerate(row):
            linear[i] -= f * b
        for i, j in pairs:
            quad[i, j] += f * (row[i] * row[j])
    # Compose the Taylor polynomial with zero-centred increments.
    diff = [Jet(ZERO, c.grad, c.hess) for c in coeffs]
    out = Jet(val)
    for i, d in enumerate(diff):
        out += d * linear[i]
    for (i, j), c in quad.items():
        out += diff[i] * diff[j] * (c.divide(2) if i == j else c)
    return out


def single(c, dual):
    reach = limit(c.value)
    if dual:
        rows = ((1 if j == 0 else 2 * (-1) ** j, (j * j,)) for j in range(reach + 1))
    else:
        rows = ((2, (j * j,)) for j in range(1, reach + 1, 2))
    return block((c,), rows)


def plane(a, b, c, dual):
    """Integral coordinates (6t−5s, 6s) or (6t,6s+5t), no approximate test."""
    check((25 * b.value**2 - a.value * c.value).hi <= 0)
    w, h = limit(a.value), limit(c.value)

    def rows():
        if dual:
            for t in range(w // 6 + 1):
                r = 6 * t
                for k in range(-h + (5 * t + h) % 6, h + 1, 6):
                    s = (k - 5 * t) // 6
                    yield (
                        (1 if t == 0 else 2) * (1 if (s + t) % 2 == 0 else -1),
                        (r * r, r * k, k * k),
                    )
        else:
            for s in range(1, h // 6 + 1, 2):
                k = 6 * s
                for r in range(-w + (6 - 5 * s + w) % 12, w + 1, 12):
                    yield 2, (r * r, r * k, k * k)

    return block((a, b, c), rows())


def coefficients(lengths, d, dual):
    u, v, f, w, z = lengths
    if dual:
        t = pi() * LENGTH**2
        a, b, c = t * (1 + d**2) * f**-2, (-2 * t) * d * (f * w) ** -1, t * w**-2
        return [t * x**-2 for x in (u, v, z)], [x * Q(1, 36) for x in (a, b, c)]
    t = pi().divide(LENGTH**2)
    a, b, c = t * f**2, 2 * t * d * f * w, t * (1 + d**2) * w**2
    return [t.divide(4) * x**2 for x in (u, v, z)], [x * Q(1, 144) for x in (a, b, c)]


def verify_tail():
    """Elementary constants in the truncation and mesh estimates."""
    one = exact(1)
    # 2*2^8 / (exp(2π/H)-1) bounds the relative alias error through a+2.
    decay = (pi() * 20).exp_negative()
    check((512 * decay * (one - decay).inverse() - ALIAS).hi < 0)
    # For the direct and reciprocal lattices, using the smallest lengths
    # allowed below, q ≥ exp(|j|H)|k|²/16. All nonzero |k| ≥ 1.
    check((pi() * Q(9, 10) * min(Q(72, LENGTH), Q(LENGTH, 1560)) ** 2 - Q(1, 16)).lo > 0)
    check((exact(LAST * H).exp_negative() * (16 * CUT) - 1).hi < 0)
    # Outside q > CUT, 128 q² exp(-q) absorbs derivatives, and the
    # growing weight is at most (16q)^6. Sum exp(-q/8) over the lattice
    # and exp(-q/8) over time. The latter is bounded by Σ exp(-j/1280).
    check(pi().hi * 128 < 31**2 * ONE)
    # exp(-192) is smaller than our binary grid. Keep a product of
    # three upper bounds as a rational number.
    rem = exact(Q(3 * CUT, 4) / 3).exp_negative().box().hi ** 3
    check(2 * 1000 * 128 * 16**6 * CUT**8 * rem * 32**5 * 1281 < TAIL)


def nodes(lengths, d, dual):
    lines, pair = coefficients(lengths, d, dual)
    half = exact(H / 2).exp_negative()
    ratio = half**-2
    step = half**6 if dual else half**-11
    # Both halves use |j|. The primal lattice includes j=0.
    t = mass = UNIT
    total = Jet(ZERO)
    for j in range(LAST + 1):
        if j or not dual:
            row = plane(*(p * t for p in pair), dual)
            for m in lines:
                row *= single(m * t, dual)
            total += row * mass
        t *= ratio
        mass *= step
    if dual:
        # The reciprocal zero mode persists at arbitrarily small time.
        total += mass * (UNIT - step).inverse()
    return total


def evaluate(lengths, d, factor):
    """Return finite jet, upper bound on full scalar, and entrywise error.

    Coordinates are the ten detuning, log and shear coordinates of 107.
    The derivative bounds below refer to those coordinates specifically.
    """
    verify_tail()
    check(all(72 * ONE <= x.value.lo <= x.value.hi <= 1560 * ONE for x in lengths))
    check(-ONE <= 40 * d.value.lo <= 40 * d.value.hi <= ONE)
    base = factor * (64 * (2 * pi()) ** 8).divide(LENGTH**11) * H
    dual = base * LENGTH**5 * prod(lengths) ** -1
    check(
        0 < base.value.lo and 0 < dual.value.lo and max(dual.value.hi, base.value.hi) < 1000 * ONE
    )
    jet = base * nodes(lengths, d, False) + dual * nodes(lengths, d, True)
    # All unsplit direct weights are positive. Bound the total mass
    # before using the relative alias estimate on its first two jets.
    upper = (jet.value.box().hi + TAIL) / (1 - ALIAS)
    error = 600 * ALIAS * upper + TAIL
    check(jet.value.box().lo > error)
    return jet, upper, error
