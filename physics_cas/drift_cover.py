"""Certify a continuous frequency band by cancelling free local oscillations.

Within an arc, z'' + w^2 z is bounded by R. Different arcs need not share
an initial phase. A single affine background a+b*t applies to every row.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

from .casimir_shells import check, lower
from .dual_scale import master
from .mixing_cover import TAU_HI, TAU_LO, integral
from .tone_data import trig

GRID = 10**10
STEPS = 10**10


@dataclass(frozen=True)
class Point:
    row: int
    time: Q
    value: Q
    sign: int
    arc: int
    delta: Q

    def record(self):
        return [self.row, str(self.time), str(self.value), self.sign, self.arc, str(self.delta)]


def sample(rows, anchors, step):
    """Each sampled instant is a necessary test under the every-instant rule."""
    out = []
    for k, r in enumerate(rows):
        n = max(1, ceil(r.width / step))
        check(n <= 64)
        for t in sorted({r.t + r.width * i / n for i in range(-n, n + 1)}):
            j = min(range(len(anchors)), key=lambda i: abs(t - anchors[i]))
            out.append(Point(k, t, r.y, r.side, j, t - anchors[j]))
    check(len(out) <= 512)
    return tuple(out)


def kernel(x, w):
    """Bound the absolute sine integral for all frequencies above w."""
    return min(x * x / 2, x / w, (99 * x * w + 25) / (140 * w * w))


@lru_cache(maxsize=65536)
def wave(d, f):
    return trig((d * f) % 1)


def column(t, f, A, R, b, side, arcs):
    s = t.sign
    c, v, e = wave(t.delta, f)
    err = R * kernel(abs(t.delta), TAU_LO * f) + 2 * A * e
    rhs = s * (t.value - b * t.time) - err
    # The LP may be rounded. Its output is just a suggestion of positive
    # weights. Cancel the level exactly and test the time sign again.
    cols = [s * GRID] + [0] * (2 * arcs)
    cols[1 + 2 * t.arc] = round(GRID * s * c)
    cols[2 + 2 * t.arc] = round(GRID * s * v)
    cols.extend(
        [ceil(-side * GRID * s * t.time), max(GRID, round(GRID * abs(t.delta))), floor(GRID * rhs)]
    )
    return tuple(cols)


def propose(table, f, A, R, b, side, arcs):
    cols = [column(t, f, A, R, b, side, arcs) for t in table]
    size = 1 + 2 * arcs
    # Hard bounds on both quadratures may complete a separating direction.
    for j in range(1, size):
        for s in (1, -1):
            v = [0] * (size + 3)
            v[j] = GRID * s
            v[-1] = -ceil(A * GRID)
            cols.append(tuple(v))
    _, _, sol = master(cols, size)
    ids = sorted(i for i in sol if i < len(table))
    if not ids:
        return ()
    return tuple(zip(ids, integral([Q(sol[i]) for i in ids]), strict=True))


def check_weights(table, f, A, R, b, side, weights):
    """Return a rigorous margin at f and its one-sided Lipschitz cost.

    Outputs are divided by the sum of the weights. This test uses only
    nonnegative prices, the exact source rows and analytic bounds.
    """
    check(weights and len({i for i, _ in weights}) == len(weights))
    level = time = rhs = cost = total = 0
    arcs = {}
    for i, p in weights:
        check(type(i) is int and 0 <= i < len(table) and type(p) is int and p > 0)
        t = table[i]
        r = p * t.sign
        total += p
        level += r
        time += r * t.time
        c, s, e = wave(t.delta, f)
        u, v = arcs.get(t.arc, (0, 0))
        arcs[t.arc] = u + r * c, v + r * s
        rhs += r * (t.value - b * t.time) - p * (R * kernel(abs(t.delta), TAU_LO * f) + A * 2 * e)
        cost += p * abs(t.delta)
    check(not level)
    if time * side < 0:
        return None
    slack = rhs - A * sum(abs(x) + abs(y) for x, y in arcs.values())
    return slack / total, TAU_HI * A * cost / total, time / total


@lru_cache(maxsize=32)
def cover(table, band, A, R, b, side, limit):
    """Greedy left-to-right certificate. An incomplete cover always stays open."""
    start, end = band
    check(0 < start <= end and A > 0 and R >= 0 and side in (-1, 1))
    arcs = 1 + max(t.arc for t in table)
    f = start
    cells = []
    for _ in range(limit):
        weights = propose(table, f, A, R, b, side, arcs)
        if not weights:
            break
        result = check_weights(table, f, A, R, b, side, weights)
        if not result or result[0] <= 0:
            break
        margin, cost, dt = result
        h = min(end, lower(f + Q(19, 20) * margin / cost, STEPS)) if cost else end
        if h <= f and f != end:
            break
        gap = lower(margin - cost * (h - f), 10**12)
        if gap <= 0:
            break
        cells.append((f, h, weights, gap, dt))
        f = h
        if f == end:
            break
    return tuple(cells)


def run(table, period, A, R, b, side, limit):
    band = tuple(1 / x for x in reversed(period))
    cells = cover(table, band, A, R, b, side, limit)
    f = cells[-1][1] if cells else band[0]
    complete = bool(cells) and f == band[1]
    return {
        "frequency": list(map(str, band)),
        "until": str(f),
        "status": "excluded" if complete else "open",
        "side": side,
        "slope": str(b),
        "cells": [[str(h), [[i, p] for i, p in w], str(g)] for _, h, w, g, _ in cells],
    }
