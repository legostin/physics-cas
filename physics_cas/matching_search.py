"""Candidate search only. All accepted matches are isolated independently."""

import itertools
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache, partial
from math import exp, floor, prod

from . import barrier_model as m
from . import flux_bounds as fb
from . import matching_bounds as bounds
from .casimir_shells import check
from .stationary import Family

SCALE = float(fb.UNIT.box().lo)
MAX_X = 115


@dataclass(frozen=True)
class Sample:
    x: float
    G: float
    y: tuple
    lengths: tuple
    shears: tuple

    @property
    def volume(self):
        return prod(self.lengths[:6])


def stationary(x, z, seed):
    model = Family(partial(m.pieces, flux=(x, 1, z), order=64), m.VOLUME)
    p = model.at(seed, [0.0, 0.0], 0)
    lengths, d = m.physical(p.y)
    return Sample(x, z, tuple(p.y), tuple(lengths), tuple(d)), p.energy.value * SCALE


def level(x, target, seed, z):
    """Use the envelope derivative at the local critical point."""
    for _ in range(9):
        p, value = stationary(x, z, seed)
        if abs(value - target) < 2.0e-8:
            return p
        a, b, u, v, f, _, n = p.lengths
        dx, dy, _ = p.shears
        k = m.CHARGE / (a * b * f * n)
        ell = 8 * m.CHARGE / (u * v * f * n)
        alpha = SCALE * exp(-sum(m.fields(p.y)[0])) / m.D
        slope = alpha * (z * k - ell * dx * dy) * k / 2
        check(slope > 0, "Не найдена возрастающая ветвь по G")
        z -= (value - target) / slope
        seed = p.y
    raise ValueError("Не удалось продолжить уровень энергии")


@lru_cache(maxsize=8)
def samples(sign, target):
    """Track neighbouring positive-curvature wells, with both flux signs."""
    v = 79856.0
    guess = v
    seed = m.MINIMUM
    out = []
    for i in range(1, MAX_X + 1, 2):
        p = level(sign * i, target, seed, guess)
        out.append(p)
        guess = p.G + (p.G - v) * (i + 1) / max(1, i - 1)
        seed, v = p.y, p.G
    return tuple(out)


def crossing(lo, hi, p6, target):
    """Solve for a real mixed flux with a prescribed wall volume."""
    f, g = lo.volume / p6 - 1, hi.volume / p6 - 1
    for _ in range(15):
        if abs(g) < 2.0e-11:
            return hi
        if abs(f) < 2.0e-11:
            return lo
        u = g / (g - f)
        x = hi.x + (lo.x - hi.x) * u
        z = hi.G + (lo.G - hi.G) * u
        p = level(x, target, hi.y, z)
        lo, hi = hi, p
        f, g = g, p.volume / p6 - 1
    raise ValueError("Не найдено пересечение")


@lru_cache(maxsize=32)
def intersections(target, ppm):
    _, ref = bounds.reference(ref_center())
    p6 = float((ref.lo + ref.hi) / 2) / (1 + ppm / 1e6)
    solutions = []
    for sign in (1, -1):
        points = samples(sign, target)
        for a, b in itertools.pairwise(points):
            if (a.volume - p6) * (b.volume - p6) <= 0:
                p = crossing(a, b, p6, target)
                if not any(abs(s.x - p.x) < 1.0e-6 for s in solutions):
                    solutions.append(p)
    return tuple(solutions)


@lru_cache(maxsize=1)
def ref_center():
    return bounds.improve(bounds.REFERENCE, fb.locate(bounds.REFERENCE))


def snap(values, digits):
    return tuple(Q(round(float(x) * 10**k), 10**k) for x, k in zip(values, digits, strict=True))


@lru_cache(maxsize=32)
def proposal(sample, energy, ppm):
    _, v = bounds.reference(ref_center())
    volume = v.scale(Q(10**6, 10**6 + ppm))
    x, z = snap((sample.x, sample.G), (5, 3))
    flux = (x, 1, z)
    c = snap((*sample.lengths, *sample.shears), (2, 4, 5, 5, 5, 5, 5, 10, 10, 10))
    for _ in range(2):
        flux, c = bounds.refine(flux, c, volume, energy)
    return flux, c


@lru_cache(maxsize=72)
def neighbours(x, target):
    """Re-adjust the long flux after choosing an integer mixed flux."""
    p = samples(1 if x > 0 else -1, target)[(abs(x) - 1) // 2]
    k = 2 * x - 4
    z0 = floor((p.G - k) / 8) * 8 + k
    return tuple((x, 1, z) for z in (z0, z0 + 8))


@lru_cache(maxsize=128)
def quantized(t, target):
    x, _, z = t
    p = samples(1 if x > 0 else -1, target)[(abs(x) - 1) // 2]
    q, _ = stationary(x, z, p.y)
    c = snap((*q.lengths, *q.shears), (3, 5, 7, 7, 6, 7, 7, 14, 14, 13))
    return fb.refine(t, c)
