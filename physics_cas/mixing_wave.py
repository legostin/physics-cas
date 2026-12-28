"""Interval evaluation of a rotated pair, with full-window and existential tests."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

from .expressions import symbols
from .holdout_rows import Reading
from .holdout_wave import Scale, cover, rounded
from .levels_models import number
from .mixing_bounds import limits
from .mixing_cover import TAU_HI, TAU_LO, check
from .tone_data import trig


def quadratures(value):
    check(isinstance(value, list) and len(value) == 2)
    return tuple(map(number, value))


def norm2(v):
    return v[0] ** 2 + v[1] ** 2


def field(v, t):
    x, y, e = trig(t % 1)
    return v[0] * x + v[1] * y, (abs(v[0]) + abs(v[1])) * e


@dataclass(frozen=True)
class Wave:
    reference: Q
    offset: Q
    drift: Q
    slow: Q
    fast: Q
    m: Q
    n: Q
    p: tuple
    q: tuple

    @classmethod
    def load(cls, spec):
        keys = ("reference", "offset", "drift", "slow", "fast", "tangent")
        check(isinstance(spec, dict) and spec.keys() == set(keys) | {"p", "q"})
        t, o, d, u, v, s = (number(spec[k]) for k in keys)
        check(u >= v > 0)
        return cls(
            t,
            o,
            d,
            u,
            v,
            2 * s / (1 + s * s),
            (1 - s * s) / (1 + s * s),
            quadratures(spec["p"]),
            quadratures(spec["q"]),
        )

    def energy(self, tau):
        return tau**2 * (norm2(self.p) / self.slow**2 + norm2(self.q) / self.fast**2)

    @property
    def curvature(self):
        r = self.slow / self.fast
        return self.energy(TAU_HI) * (r + 1 / r) / 2

    def point(self, t):
        dt = t - self.reference
        x, e = field(self.p, dt / self.slow)
        y, h = field(self.q, dt / self.fast)
        signal = self.m * (x * x - y * y) / 2 + self.n * x * y
        err = abs(self.m) * (e * (2 * abs(x) + e) + h * (2 * abs(y) + h)) / 2
        err += abs(self.n) * (abs(y) * e + abs(x) * h + e * h)
        return rounded(self.offset + dt * self.drift + signal, err)


def observation(wave, reading, k, scale, tolerance):
    gate = reading.convert(scale, k) if scale else reading.gate(k)
    check(not reading.inverse or scale is not None)
    interval = cover(wave, reading.l, reading.r, tolerance)
    box = interval.outer
    # For each of the two one-sided tests, retain a possibly different time.
    # Continuity then supplies a single time inside the gate.
    some = min(interval.at_b.low - gate.low, gate.high - interval.at_a.high)
    every = min(box.low - gate.low, gate.high - box.high)
    gap = box.gap(gate)
    status = "refuted" if gap else "all" if every >= 0 else "some" if some >= 0 else "unresolved"
    return {
        "some": str(some),
        "all": str(every),
        "gap": str(gap),
        "range": box.record(),
        "status": status,
        "cells": interval.cells,
    }


def evaluate(spec):
    check(
        isinstance(spec, dict)
        and {"wave", "law", "jump"}
        <= spec.keys()
        <= {"wave", "law", "jump", "data", "shifts", "tolerance"}
    )
    w = Wave.load(spec["wave"])
    T, E = limits(spec["law"])
    jump = None if spec["jump"] == "free" else number(spec["jump"])
    tol = number(spec.get("tolerance", "1/1000"))
    shifts = spec.get("shifts", {})
    check(tol > 0 and isinstance(shifts, dict) and (jump is None or jump >= 0))
    if shifts:
        symbols(list(shifts))
    shift = {k: number(v) for k, v in shifts.items()}
    difference = max([Q(0), *shift.values()]) - min([Q(0), *shift.values()])
    low, high = w.energy(TAU_LO), w.energy(TAU_HI)
    out = {
        "energy": [str(low), str(high)],
        "mixing": [str(w.m), str(w.n)],
        "jump_used": str(difference),
        "status": "forecast",
    }
    if w.slow > T or low > E or (jump is not None and difference > jump):
        out["status"] = "refuted"
    elif high > E:
        out["status"] = "unresolved"
    if "data" not in spec:
        return out
    data = spec["data"]
    check(
        isinstance(data, dict)
        and {"series", "multiplier"} <= data.keys() <= {"series", "multiplier", "scale"}
    )
    scale = Scale.load(data["scale"]) if "scale" in data else None
    groups = data["series"]
    k = number(data["multiplier"])
    check(k >= 0 and isinstance(groups, dict) and groups)
    symbols(list(groups))
    count = 0
    tables = {}
    for g, rows in sorted(groups.items()):
        check(isinstance(rows, dict) and rows)
        count += len(rows)
        check(count <= 512)
        symbols(list(rows))
        row = replace(w, offset=w.offset + shift.get(g, 0))
        tables[g] = {
            key: observation(row, Reading.load(rec), k, scale, tol)
            for key, rec in sorted(rows.items())
        }
    cases = {v["status"] for r in tables.values() for v in r.values()} | {out["status"]}
    test = next(s for s in ("refuted", "unresolved", "some", "all") if s in cases)
    return out | {"rows": tables, "status": test}
