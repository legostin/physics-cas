"""Clock designs with a linear background, an unknown phase and frequency cells."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, isqrt

from .dual_scale import check
from .levels_models import number
from .tone_data import UNIT, trig

TAU = Q(44, 7)


@dataclass(frozen=True)
class Gate:
    t: Q
    value: Q
    width: Q
    left: Q
    right: Q


@dataclass(frozen=True)
class Wave:
    c: Q
    s: Q
    error: Q


@dataclass(frozen=True)
class Series:
    rows: tuple
    reference: Q
    jitter: Q
    drift: bool
    centroid: bool

    def wave(self, row, f, pad=Q(0)):
        """The unknown phase is always defined at the same reference time."""
        if not f:
            return Wave(Q(0), Q(0), Q(0))
        check(0 <= pad < f)
        c, s, truncation = trig((row.t * f) % 1)
        speed = TAU * (f + pad)
        timing = max(row.left, row.right) * speed
        if self.centroid:
            # -L ≤ X ≤ R implies E[X²] ≤ L*R + (R-L) E[X].
            moment = row.left * row.right + abs(row.right - row.left) * self.jitter
            timing = min(timing, self.jitter * speed + moment * speed**2 / 2)
        error = truncation + timing + TAU * abs(row.t) * pad
        return Wave(c, s, Q(ceil(error * UNIT), UNIT))

    def design(self, f, pad=Q(0)):
        return tuple(self.wave(r, f, pad) for r in self.rows)

    def basis(self, row):
        return (1, row.t) if self.drift else (1,)


def parse(spec, readings=None):
    t0 = number(spec.get("reference", 0))
    jitter = number(spec.get("jitter", 0))
    drift = spec.get("drift", False)
    centroid = spec.get("centroid", False)
    check(jitter >= 0 and type(drift) is bool and type(centroid) is bool)
    rows = spec["readings"] if readings is None else readings
    check(isinstance(rows, list) and (2 if readings is None else 1) <= len(rows) <= 512)
    data = []
    for r in rows:
        check(isinstance(r, list) and len(r) in (3, 5))
        t, y, w, *endpoints = map(number, r)
        a, b = endpoints or (t, t)
        check(a <= t <= b and w > 0)
        data.append(Gate(t - t0, y, w, t - a + jitter, b - t + jitter))
    return Series(tuple(data), t0, jitter, drift, centroid)


def periods(spec):
    raw = spec.get("periods", [])
    check(isinstance(raw, list) and len(raw) <= 64)
    chosen = tuple(map(number, raw))
    check(all(x > 0 for x in chosen) and len(set(chosen)) == len(chosen))
    menu = set(chosen)
    if "grid" in spec:
        g = spec["grid"]
        check(isinstance(g, list) and len(g) == 3 and type(g[2]) is int and 1 <= g[2] <= 512)
        lo, hi = map(number, g[:2])
        check(0 < lo < hi)
        menu.update(g[2] / (i / lo + (g[2] - i) / hi) for i in range(g[2] + 1))
    return chosen, tuple(sorted(menu))


def interval(v):
    check(isinstance(v, list) and len(v) == 2)
    a, b = map(number, v)
    check(0 < a <= b)
    return a, b


def radius(a, b):
    """Round an upper bound on the norm outwards, exact on the axes."""
    q = a * a + b * b
    if not q:
        return Q(0)
    d = 10**14
    k = isqrt((q.numerator * d * d) // q.denominator)
    if Q(k, d) ** 2 == q:
        return Q(k, d)
    u, v = sorted([abs(a), abs(b)])
    # Dual of the octagon in sweep_solver; remains valid at tiny scales.
    return min(v + Q(3, 7) * u, Q(k + 1, d))


def score(series, wave, law):
    """Evaluate a locked sinusoid with no further fit."""
    x, y = map(Q, law["wave"])
    m, v = map(Q, law["affine"])
    check(series.drift or not v)
    norm = radius(x, y)
    low = high = Q(0)
    for row, g in zip(series.rows, wave, strict=True):
        error = abs(m + v * row.t + x * g.c + y * g.s - row.value)
        low = max(low, (error - norm * g.error) / row.width)
        high = max(high, (error + norm * g.error) / row.width)
    return [str(low), str(high)]
