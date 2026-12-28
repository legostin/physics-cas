"""Certified ranges of a frozen product waveform on arbitrary observation intervals."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from heapq import heappop, heappush
from math import ceil, floor

from .beat_plan import TAU, parameters
from .levels_models import number
from .tone_data import trig

SCALE = 10**12


def check(ok, why="Проверьте постановку задачи holdout"):
    if not ok:
        raise ValueError(why)


@dataclass(frozen=True)
class Band:
    low: Q
    high: Q

    def record(self):
        return [str(self.low), str(self.high)]

    def expand(self, margin):
        return Band(self.low - margin, self.high + margin)

    def contains(self, other):
        return self.low <= other.low and self.high >= other.high

    def gap(self, other):
        return max(self.low - other.high, other.low - self.high, Q(0))


def rounded(y, e):
    return Band(Q(floor((y - e) * SCALE), SCALE), Q(ceil((y + e) * SCALE), SCALE))


@dataclass(frozen=True)
class Wave:
    reference: Q
    offset: Q
    drift: Q
    period: Q
    slow: Q
    center: Q
    cosine: Q
    sine: Q
    norm: Q

    @classmethod
    def load(cls, row):
        common = {"reference", "offset", "drift"}
        extra = {"period", "slow", "cos", "sin", "slow_center"}
        check(isinstance(row, dict) and row.keys() in (common, common | extra))
        a, b, c = (number(row[k]) for k in ("reference", "offset", "drift"))
        if row.keys() == common:
            return cls(a, b, c, Q(1), Q(1), Q(0), Q(0), Q(0), Q(0))
        p, s, u, v, r, t, n = parameters(row)
        return cls(r, b, c, p, s, t, u, v, n)

    @property
    def curvature(self):
        return self.norm * TAU**2 * (1 / self.period + 1 / self.slow) ** 2

    def point(self, t, shape=False):
        dt = t - self.reference
        y = Q(0) if shape else self.offset + self.drift * dt
        if not self.norm:
            return Band(y, y)
        u, v, e = trig(dt / self.period)
        w, _, h = trig((dt - self.center) / self.slow)
        y += (self.cosine * u + self.sine * v) * w
        return rounded(y, self.norm * (e + h + e * h))


@dataclass(frozen=True)
class Enclosure:
    outer: Band
    a: Q
    b: Q
    at_a: Band
    at_b: Band
    cells: int

    def record(self):
        return {
            "outer": self.outer.record(),
            "minimum_sample": [str(self.a), *self.at_a.record()],
            "maximum_sample": [str(self.b), *self.at_b.record()],
            "cells": self.cells,
        }


def cover(wave, l, h, tolerance=Q(1, 10**6), limit=2048):
    """Enclose extrema, retaining a model evaluation near each extreme.

    Chord error is at most width² times a uniform bound on |f''| divided by 8.
    A cell already inside both tolerances never needs to be revisited.
    """
    l, h, tolerance = Q(l), Q(h), Q(tolerance)
    check(l <= h and tolerance >= 0 and type(limit) is int and 1 <= limit <= 50000)
    c = wave.curvature
    queue = []
    best_min = best_max = l
    sample = lru_cache(maxsize=limit + 1)(wave.point)
    small = large = sample(l)
    outer = None

    def push(start, end):
        nonlocal best_min, best_max, small, large
        x, y = sample(start), sample(end)
        for t, g in ((start, x), (end, y)):
            if g.high < small.high:
                best_min, small = t, g
            if g.low > large.low:
                best_max, large = t, g
        bound = Band(min(x.low, y.low), max(x.high, y.high)).expand(c * (end - start) ** 2 / 8)
        priority = max(small.high - bound.low, bound.high - large.low)
        heappush(queue, (-priority, start, end, bound))

    push(l, h)
    cells = 1
    while queue:
        _, s, t, b = heappop(queue)
        gap = max(small.high - b.low, b.high - large.low)
        if (
            gap > tolerance
            and c
            and s < t
            and cells < limit
            and c * (t - s) ** 2 / 8 > tolerance / 16
        ):
            u = (s + t) / 2
            push(s, u)
            push(u, t)
            cells += 1
            continue
        outer = b if outer is None else Band(min(outer.low, b.low), max(outer.high, b.high))
    check(outer.contains(small) and outer.contains(large))
    return Enclosure(outer, best_min, best_max, small, large, cells)


@dataclass(frozen=True)
class Scale:
    """A reciprocal measurement is centered at 1/base in the same absolute unit."""

    base: Q
    unit: Q

    @classmethod
    def load(cls, raw):
        check(isinstance(raw, dict) and raw.keys() == {"base", "unit"})
        ratio = cls(number(raw["base"]), number(raw["unit"]))
        check(ratio.base > 0 and ratio.unit > 0)
        return ratio

    def convert(self, band, *, inverse=False, back=False):
        if not inverse:
            return band
        ref = 1 / self.base if back else self.base
        check(
            ref + band.low * self.unit > 0, "Интервал отношения содержит неположительные значения"
        )

        def f(x):
            return -x / (ref * (ref + x * self.unit))

        return Band(f(band.high), f(band.low))
