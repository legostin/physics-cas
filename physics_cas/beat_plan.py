"""Choose three equally spaced future comparisons for a pair of product signals and a null."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, isqrt

from .anchor_geometry import check
from .levels_models import number
from .tone_data import trig

SCALE = 10**9
TAU = Q(44, 7)


def parameters(row):
    p, s, u, v, r, t = (
        number(row[k]) for k in ("period", "slow", "cos", "sin", "reference", "slow_center")
    )
    check(p > 0 and s > 0)
    z = u * u + v * v
    amp = Q(isqrt(z.numerator * SCALE**2 // z.denominator) + 1, SCALE) if z else Q(0)
    return p, s, u, v, r, t, amp


def curve(model, start, n, width):
    """Outward enclosure. Arbitrary nonnegative exposure with exactly known centroid."""
    p, s, u, v, r, t, amp = parameters(model)
    bend = amp * TAU**2 * (1 / p + 1 / s) ** 2
    points = []
    for j in range(n):
        a = start + j - r
        c, f, e = trig(a / p)
        d, _, w = trig((a - t) / s)
        y = (u * c + v * f) * d
        # The expectation of the first Taylor term about the centroid vanishes.
        pad = amp * (e + w + e * w) + bend * width**2 / 2
        points.append((floor(SCALE * (y - pad)), ceil(SCALE * (y + pad))))
    return points


def schedule(models, first, count, max_step, width):
    """Integer indexing gives spacing in the time unit used by the models."""
    check(
        isinstance(models, list) and len(models) == 2 and all(isinstance(m, dict) for m in models)
    )
    start, half = number(first), number(width)
    check(
        type(count) is int and 3 <= count <= 1500 and type(max_step) is int and 1 <= max_step <= 365
    )
    check(0 <= half <= Q(1, 2))
    signals = [curve(m, start, count, half) for m in models]
    best = None
    seen = 0
    for step in range(1, min(max_step, (count - 1) // 2) + 1):
        for i in range(step, count - step):
            values = [(0, 0)]
            for g in signals:
                a, b = g[i - step]
                y, z = g[i]
                c, d = g[i + step]
                values.append((2 * y - b - d, 2 * z - a - c))
            margin = min(max(a - d, c - b) for (a, b), (c, d) in combinations(values, 2))
            item = (margin, -i, -step, values)
            seen += 1
            if best is None or item > best:
                best = item
    gap, i, step, values = best
    at = [start - i + step, start - i, start - i - step]
    return {
        "times": list(map(str, at)),
        "spacing": -step,
        "candidates": seen,
        "intervals": [[str(Q(u, 2 * SCALE)), str(Q(v, 2 * SCALE))] for u, v in values],
        "gap": str(Q(max(gap, 0), 2 * SCALE)),
        "halfwidth_limit": str(Q(max(gap, 0), 8 * SCALE)),
        "status": "separated" if gap > 0 else "overlap",
    }


def open_plan(plan, data):
    """Use the previously selected epochs. Do not refit phases, drift or signal strength."""
    check(isinstance(data, dict) and data.keys() == {"times", "readings", "errors"})
    check(all(isinstance(v, list) and len(v) == 3 for v in data.values()))
    check(
        list(map(number, data["times"])) == list(map(Q, plan["times"])), "Другие моменты измерений"
    )
    y = list(map(number, data["readings"]))
    e = list(map(number, data["errors"]))
    check(min(e) >= 0)
    c = y[1] - (y[0] + y[2]) / 2
    w = e[1] + (e[0] + e[2]) / 2
    accepted = [i for i, (a, b) in enumerate(plan["intervals"]) if c + w >= Q(a) and c - w <= Q(b)]
    return {"interval": [str(c - w), str(c + w)], "accepted": accepted}
