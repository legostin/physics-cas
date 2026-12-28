"""Interval coefficients of the quadratic response along a segment of states."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from .evolve_bounds import up
from .evolve_model import Box, outward, point, root
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO, check
from .mixing_wave import field, norm2
from .segment_family import family

GRID = 10**10


@dataclass(frozen=True)
class Arc:
    """For 0 ≤ u ≤ 1, h = u(1-u), bound (1-u)a + ub - hd."""

    a: Box
    b: Box
    d: Box

    def at(self, u, h=None):
        u = Q(u)
        check(0 <= u <= 1)
        if h is None:
            h = u * (1 - u)
        check(h >= 0)
        return self.a.scale(1 - u) + self.b.scale(u) - self.d.scale(h)

    def scale(self, w):
        return Arc(self.a.scale(w), self.b.scale(w), self.d.scale(w))

    def __add__(self, other):
        return Arc(self.a + other.a, self.b + other.b, self.d + other.d)

    def linear(self):
        # Lower support on the lifted coordinates (1,u,h).
        return self.a.lo, self.b.lo - self.a.lo, -self.d.hi

    def extrema(self):
        low, u = minimum(*self.linear())
        high, v = minimum(*self.scale(-1).linear())
        return Box(low, -high), (u, v)

    def record(self):
        return [x.record() for x in (self.a, self.b, self.d)]


def minimum(a, b, c):
    a, b, c = map(Q, (a, b, c))
    pts = [Q(0), Q(1)]
    if c < 0:
        s = (b + c) / (2 * c)
        if 0 < s < 1:
            pts.append(s)
    return min((a + b * i + c * i * (1 - i), i) for i in pts)


def params(report, spec):
    f = family(report)
    w = f.waves[0]
    if spec["kind"] == "clock":
        return (w.m / 2, -w.m / 2, w.n), f.signal_error
    check(spec["kind"] == "gravity" and "D" in report["potential"])
    x, y = f.tube
    q, a, d, h = map(number, spec["charges"])
    D = Q(report["potential"]["D"])
    R = Q(report["potential"]["response"])
    s = q * D - a
    k = (d * D - h) / R
    # u_i = P sin(X_i/P) cos(X_j/P). Both |u_i| and |Y_i| are bounded
    # by the same tube. Expand the difference one factor at a time.
    e = f.distance + x * (x * x + 3 * y * y) / (6 * f.radius)
    g = f.distance + y * (y * y + 3 * x * x) / (6 * f.radius)
    err = up(2 * abs(k) * ((abs(s) * x + y) * e + (abs(s) * y + x) * g))
    return (k * (s + w.m), k * (s - w.m), 2 * k * w.n), err


@lru_cache(maxsize=128)
def frequencies(w):
    return (
        Box(TAU_LO, TAU_HI).scale(1 / w.slow),
        Box(TAU_LO, TAU_HI).scale(1 / w.fast),
        root(norm2(w.p)).hi,
        root(norm2(w.q)).hi,
    )


@lru_cache(maxsize=32768)
def sample(v, turns):
    p, e = field(v, turns)
    q, g = field((v[1], -v[0]), turns)
    return Box(p - e, p + e), Box(q - g, q + g)


@lru_cache(maxsize=49152)
def measure(w, abc, t, radius, pad):
    # a*x² + b*y² + c*xy with an arbitrary positive exposure of known centroid.
    t, radius, pad = Q(t), Q(radius), Q(pad)
    check(radius >= 0 and pad >= 0)
    a, b, c = abc
    X, U = sample(w.p, (t - w.reference) / w.slow)
    Y, V = sample(w.q, (t - w.reference) / w.fast)
    value = X.absolute().power(2).scale(a) + Y.absolute().power(2).scale(b) + (X * Y).scale(c)
    if radius:
        u, v, A, B = frequencies(w)

        def widen(q, cap):
            return q + Box(-cap, cap)

        x, y = widen(X, u.hi * A * radius), widen(Y, v.hi * B * radius)
        dx, dy = widen(U, u.hi * A * radius), widen(V, v.hi * B * radius)
        # Retain the sign of the second derivative. The unknown second
        # central moment ranges from zero up to the squared time radius.
        dxx = (point(norm2(w.p)) - x.absolute().power(2).scale(2)) * u.power(2)
        dyy = (point(norm2(w.q)) - y.absolute().power(2).scale(2)) * v.power(2)
        dxy = (dx * dy * u * v).scale(2) - (x * y) * (u.power(2) + v.power(2))
        second = dxx.scale(2 * a) + dyy.scale(2 * b) + dxy.scale(c)
        value += second * Box(Q(0), radius**2 / 2)
    return outward(value + Box(-pad, pad), GRID)


def readings(report, spec, times):
    f = family(report)
    radius = number(spec["radius"])
    check(
        radius >= 0
        and f.ref - f.horizon <= min(times) - radius
        and max(times) + radius <= f.ref + f.horizon
    )
    abc, err = params(report, spec)
    return [
        Arc(*(measure(w, abc, t, radius, err if i < 2 else Q(0)) for i, w in enumerate(f.waves)))
        for t in times
    ]


def contrast(data, weights):
    zero = Box(Q(0), Q(0))
    return sum((data[i].scale(q) for i, q in weights.items()), Arc(zero, zero, zero))
