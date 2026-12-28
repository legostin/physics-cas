"""Local fifth-force intervals for the two periodic responses of study 082."""

from fractions import Fraction as Q

from .evolve_model import Box, outward, root
from .levels_models import number
from .mixing_cover import TAU_HI, check
from .mixing_wave import Wave, field, norm2


def state(report, left, right):
    """Original field axes on a whole time window, including the orbit error."""
    left, right = Q(left), Q(right)
    z = report["orbit"]
    check(z["status"] == "bounded")
    w = Wave.load(z["reference"])
    h = number(report["input"]["horizon"])
    check(w.reference - h <= left <= right <= w.reference + h)
    t = (left + right) / 2 - w.reference

    def mode(v, period):
        a, e = field(v, t / period)
        e += TAU_HI * root(norm2(v)).hi * (right - left) / (2 * period)
        return Box(a - e, a + e)

    x, y = mode(w.p, w.slow), mode(w.q, w.fast)
    s = Q(z["reference"]["tangent"])
    d = root(1 + s * s)
    f = Box(1 / d.hi, 1 / d.lo)
    pad = Q(z["distance"])
    a, b = (x - y.scale(s)) * f, (y + x.scale(s)) * f
    if z["swap"]:
        a, b = b, a
    return tuple(outward(v + Box(-pad, pad), 10**18) for v in (a, b))


def gradient(x, y, radius_sq):
    # |P sin(u/P) cos(v/P)-u| ≤ (|u|³+3|uv²|)/(6P²).
    check(radius_sq > 0)

    def component(u, v):
        a, b = u.absolute().hi, v.absolute().hi
        error = a * (a * a + 3 * b * b) / (6 * radius_sq)
        return u + Box(-error, error)

    return component(x, y), component(y, x)


def eta(report, left, right, s, delta, response):
    """η times 10^18. Charges and normalization are supplied separately."""
    x, y = state(report, left, right)
    s, delta, response = map(Q, (s, delta, response))
    check(response > 0)
    a, b = gradient(x, y, Q(report["potential"]["radius_sq"]))
    both = a.absolute().power(2) + b.absolute().power(2)
    return outward((both.scale(s) + (a * b).scale(2)).scale(delta / response), 10**12)
