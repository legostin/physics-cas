"""Parallel electric and magnetic backgrounds, with no axion or potential."""

from fractions import Fraction as Q
from math import isqrt

import sympy as sp

from .enclose_drive import sqrt_bounds
from .enclose_family import Band
from .tube_models import Y, density, reciprocal

ONE = Band(Q(1), Q(1))
UNIT = Band(Q(0), Q(1))


def root(x):
    v = Q(isqrt(x.numerator), isqrt(x.denominator))
    if v * v == x:
        return Band(v, v)
    return Band(*map(Q, sqrt_bounds(sp.Rational(x))))


def fractions(w, squared):
    """Outer bounds only. Invert H below one and swap the two fractions."""
    if w.contains(1) and squared.contains(1):
        return [UNIT.show()]
    out = []
    for swap in (False, True):
        z = reciprocal(squared) if swap else squared
        if z.hi <= 1:
            continue
        # w is a convex combination of 1/h and h. Here h>=1.
        h = Band(max(Q(1), root(z.lo).lo, w.lo, 1 / w.hi), root(z.hi).hi)
        if h.lo > h.hi:
            continue
        a = UNIT if h.lo == 1 else UNIT.meet((w * h - ONE) * reciprocal(h.square() - ONE))
        if a is not None:
            out.append((ONE - a if swap else a).show())
    return out


def screen(trial, squared, center, f):
    """Seek a smooth solution on [0,1], not merely a local quadratic root."""
    w = Band.parse(trial["outer"]["electric"])
    result = {"electric_fraction_outer": fractions(w, squared)}
    if not result["electric_fraction_outer"]:
        return result | {"status": "excluded"}
    result["status"] = "unresolved"
    h = root(center).lo
    if h * h != center or h == 1:
        return result
    w0 = Q(trial["point"]["electric"][0])
    a = (h * w0 - 1) / (h * h - 1)
    if not 0 < a < 1 or (2 * a - 1) * (2 * a * h - w0) <= 0:
        return result
    d = density(f)
    delta = sp.Poly(d**2 - 4 * a * (1 - a) * d.subs(Y, 0) ** 2, Y)
    if delta.count_roots(0, 1):
        return result
    # Distinct roots everywhere and the axis selects the same sign.
    return result | {
        "status": "witness",
        "electric_fraction": str(a),
        "H": str(h),
        "branch": "plus" if a > Q(1, 2) else "minus",
        "discriminant_roots": 0,
    }
