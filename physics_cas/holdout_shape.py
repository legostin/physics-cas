"""Eliminate both affine coefficients with uncertain and even overlapping time gates."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache

from .holdout_wave import Band, check, cover


@dataclass(frozen=True)
class Gate:
    name: str
    # Each pair describes a line c - b*t in the unknown slope b.
    lower: tuple
    upper: tuple

    def limits(self, b):
        return (
            min(c - b * t for t, c in self.lower),
            max(c - b * t for t, c in self.upper),
        )


def grid(w, sample, rows, cells):
    grid = {}
    for name, row in rows.items():
        n = cells if w.norm and row.l != row.r else 1
        step = (row.r - row.l) / n
        nodes = tuple(
            (t - w.reference, sample(t))
            for t in (row.l + j * step for j in range(n + 1 if step else 1))
        )
        grid[name] = nodes, w.curvature * step**2 / 8
    return grid


def constraints(points, bands, *, outer):
    for name, (nodes, pad) in points.items():
        if outer:
            y = bands[name].expand(pad)
            lower = tuple((t, y.low - g.high) for t, g in nodes)
            upper = tuple((t, y.high - g.low) for t, g in nodes)
        else:
            y = bands[name]
            lower = tuple((t, y.low - g.low) for t, g in nodes)
            upper = tuple((t, y.high - g.high) for t, g in nodes)
        yield Gate(name, lower, upper)


def forbid(left, right, b):
    """All node pairs fail at b. Intersect their strict bad half-lines."""
    low = high = None
    for s, y in left.lower:
        for t, z in right.upper:
            d, c = s - t, y - z
            check(d * b < c)
            if d < 0:
                v = c / d
                low = v if low is None else max(low, v)
            elif d > 0:
                v = c / d
                high = v if high is None else min(high, v)
    return low, high


def solve(gates, *, limit=1024):
    """Grow the connected forbidden component containing zero, never skipping a tie."""
    lo = hi = b = Q(0)
    steps = []
    for _ in range(limit):
        ends = [g.limits(b) for g in gates]
        i = max(range(len(gates)), key=lambda i: ends[i][0])
        j = min(range(len(gates)), key=lambda i: ends[i][1])
        if ends[i][0] <= ends[j][1]:
            return {
                "status": "possible",
                "offset": str((ends[i][0] + ends[j][1]) / 2),
                "drift": str(b),
            }
        x, y = forbid(gates[i], gates[j], b)
        steps.append(
            [
                gates[i].name,
                gates[j].name,
                None if x is None else str(x),
                None if y is None else str(y),
            ]
        )
        lo = None if lo is None or x is None else min(lo, x)
        hi = None if hi is None or y is None else max(hi, y)
        if lo is None and hi is None:
            return {"status": "refuted", "forbidden": steps}
        b = min((v for v in (lo, hi) if v is not None), key=abs)
    return {"status": "unresolved"}


def disjoint(rows):
    """Maximum number of strictly separated closed gates, by earliest finish."""
    end = None
    names = []
    for name, row in sorted(rows.items(), key=lambda item: item[1].r):
        if end is None or row.l > end:
            end = row.r
            names.append(name)
    return names


def constant_offsets(w, p, rows):
    """Sufficient flat backgrounds valid for every time in every gate."""
    clean = replace(w, offset=Q(0), drift=Q(0))
    envelopes = {n: cover(clean, r.l, r.r, p.tolerance).outer for n, r in rows.items()}
    result = {}
    for k in p.levels:
        bands = {n: r.convert(p.scale, k) for n, r in rows.items()}
        a = max(bands[n].low - s.low for n, s in envelopes.items())
        b = min(bands[n].high - s.high for n, s in envelopes.items())
        if a <= b:
            result[str(k)] = Band(a, b).record()
    if not result:
        return {}
    return {"uniform": {"offsets": result, "shapes": {n: s.record() for n, s in envelopes.items()}}}


def assess(w, p, rows, *, depth=6):
    keys = disjoint(rows)
    if len(keys) < 3:
        return {"status": "insufficient", "separated": keys}
    sample = lru_cache(maxsize=None)(lambda t: w.point(t, shape=True))
    levels = {}
    for j in range(depth + 1):
        cells = 2**j
        points = grid(w, sample, rows, cells)
        for k in p.levels:
            if str(k) in levels:
                continue
            bands = {n: r.convert(p.scale, k) for n, r in rows.items()}
            inner = solve(list(constraints(points, bands, outer=False)))
            if inner["status"] == "possible":
                levels[str(k)] = inner | {"cells": cells}
                continue
            outer = solve(list(constraints(points, bands, outer=True)))
            if outer["status"] == "refuted":
                levels[str(k)] = outer | {"cells": cells}
        if len(levels) == len(p.levels) or not w.norm or all(r.l == r.r for r in rows.values()):
            break
    for k in p.levels:
        levels.setdefault(str(k), {"status": "unresolved", "cells": cells})
    return {
        "status": levels[str(p.primary)]["status"],
        "separated": keys,
        "levels": levels,
        **constant_offsets(w, p, rows),
    }
