"""Locate both crossings when the retained prices have two values."""

from fractions import Fraction as Q
from functools import lru_cache

from .casimir_shells import check, relative
from .escape_bounds import envelope, face
from .evolve_model import point
from .facet_series import UNIT, coefficients, coordinate, grid_root
from .vacuum_series import Box


@lru_cache(maxsize=2048)
def slice_value(k, d, p, cut, q):
    """F at the squared lengths (1,...,1,q,...,q), q >= 1."""
    if q == 1:
        return face(d, p, cut)[2].scale(d)
    a, b = q.denominator, q.numerator
    check(0 < k < d and 1 <= q)
    counts = coefficients((a,) * k + (b,) * (d - k), a * cut)
    lo = hi = 0
    for m, c in counts.items():
        if m:
            x, y = grid_root(a, m, p)
            lo += x * c
            hi += y * c
    return relative(Box(Q(lo, UNIT), Q(hi, UNIT) + envelope(d, p, cut)))


def slice_cost(values, p, q):
    k = values.count(values[0])
    a, b = values[0], values[-1]
    return point(k * a) + coordinate(q.denominator, q.numerator, p).scale((len(values) - k) * b)


def refine(probe, left, right, sign, depth):
    """Shrink a verified interval, never choose the sign of an undecided point."""
    for _ in range(depth):
        old = left, right
        for u in (Q(1, 2), Q(1, 4), Q(3, 4)):
            m = left + u * (right - left)
            h = probe(m)
            if h.lo > 0:
                if sign > 0:
                    left = m
                else:
                    right = m
                break
            if h.hi < 0:
                if sign < 0:
                    left = m
                else:
                    right = m
                break
        if (left, right) == old:
            break
    return [{"q": str(q), "energy": probe(q).record()} for q in (left, right)]


def crossings(values, p, cut, scale, shape, depth):
    """A positive energy outside and a negative energy inside enclose each zero."""
    d = len(values)
    k = values.count(values[0])
    check(len(set(values)) == 2 and len(set(shape[:k])) == len(set(shape[k:])) == 1)
    q = Q(shape[-1], shape[0])
    check(q > 1)

    def probe(x):
        return slice_cost(values, p, x).scale(scale) - slice_value(k, d, p, cut, x)

    check(probe(Q(1)).lo > 0 and probe(q).hi < 0)
    lower = refine(probe, Q(1), q, 1, depth)
    outside = q * 2
    for _ in range(16):
        if probe(outside).lo > 0:
            upper = refine(probe, q, outside, -1, depth)
            break
        outside *= 2
    else:
        # A certified positive limit still implies the second crossing.
        upper = None
    return {"cheap": k, "dear": d - k, "lower": lower, "upper": upper}
