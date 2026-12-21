"""Validated one-parameter inversion and worst-case residual diameter of a future reading."""

from dataclasses import dataclass
from heapq import heappop, heappush

import sympy as sp

from .design import Span, conditional, feasible, raw
from .expressions import symbols
from .measure_models import number
from .validated import Interval, Unresolved


def parse(spec):
    if not isinstance(spec, dict) or set(spec) - {"parameter", "interval", "depth", "plan_depth"}:
        raise ValueError("Проверьте настройки scan")
    (variable,) = symbols([spec.get("parameter")])
    domain = spec.get("interval")
    if not isinstance(domain, list) or len(domain) != 2:
        raise ValueError("Задайте две границы для scan")
    a, b = map(number, domain)
    depth = spec.get("depth", 9)
    grid = spec.get("plan_depth", min(6, depth) if type(depth) is int else 0)
    if (
        a >= b
        or type(depth) is not int
        or type(grid) is not int
        or not 0 <= grid <= depth <= 14
        or grid > 10
    ):
        raise ValueError("Нужен непустой интервал и 0 ≤ plan_depth ≤ depth ≤ 14, plan_depth ≤ 10")
    return variable, Span(a, b), depth, grid


@dataclass(frozen=True)
class Cell:
    domain: Span
    status: str
    signals: dict
    outer: dict
    inner: dict
    reason: str | None = None

    def reading(self, p, inside):
        offset = (self.inner if inside else self.outer)[p.group]
        v = raw(self.signals[p.name], inside).pad(p.error)
        if v.empty:
            return None
        return Span(v.lo + offset.lo, v.hi + offset.hi)

    def describe(self):
        return {
            "interval": self.domain.report(),
            "status": self.status,
            "reason": self.reason,
            "predictions": {k: v.report() for k, v in self.signals.items()},
        }


def merge(cells):
    union = []
    for c in cells:
        if union and c.domain.lo == union[-1].hi:
            union[-1] = Span(union[-1].lo, c.domain.hi)
        else:
            union.append(c.domain)
    return [v.report() for v in union]


def width(cells):
    return cells[-1].domain.hi - cells[0].domain.lo if cells else sp.S.Zero


def diameter(intervals):
    """Worst parameter spread at a common readout. Starts precede ends at a tie."""
    events = []
    for idx, (p, y) in enumerate(intervals):
        events.extend(((y.lo, 0, idx), (y.hi, 1, idx)))
    live = set()
    lower, upper = [], []
    best = None
    for y, close, idx in sorted(events):
        if close:
            live.remove(idx)
            continue
        live.add(idx)
        p = intervals[idx][0]
        heappush(lower, (p.lo, idx))
        heappush(upper, (-p.hi, idx))
        for heap in (lower, upper):
            while heap[0][1] not in live:
                heappop(heap)
        lo, hi = lower[0][0], -upper[0][0]
        if best is None or hi - lo > best[0]:
            best = (hi - lo, y, lo, hi)
    return best


def recommend(outer, inner, future):
    if not inner or not future or any(c.reason for c in outer):
        return None
    scores = {}
    for probe in future:

        def evaluate(cells, inside, p=probe):
            return diameter(
                [(c.domain, v) for c in cells if (v := c.reading(p, inside)) is not None]
            )

        a, b = evaluate(inner, True), evaluate(outer, False)
        lo, hi = a[0] if a else sp.S.Zero, b[0]
        if lo > hi:
            raise ArithmeticError("Несовместимые оценки диаметра")
        scores[probe.name] = (lo, hi, a)
    best = min(scores, key=lambda k: (scores[k][1], k))
    return {
        "next": best,
        "minimax_certified": all(
            scores[best][1] <= lo for name, (lo, _, _) in scores.items() if name != best
        ),
        "bounds": {
            name: {
                "lower": str(lo),
                "upper": str(hi),
                "shared": None
                if not pair
                else {"reading": str(pair[1]), "parameters": list(map(str, pair[2:]))},
            }
            for name, (lo, hi, pair) in scores.items()
        },
    }


def scan(config, predict, probes, biases, observed):
    variable, domain, depth, grid = config
    future = [v for k, v in probes.items() if k not in observed]
    if len({p.cost for p in future}) > 1:
        raise ValueError("Для выбора одного измерения scan нужны одинаковые стоимости")
    leaves = []
    stack = [(domain, 0)]
    count = 0
    while stack:
        cell, level = stack.pop()
        count += 1
        try:
            signals = predict(Interval.point(cell.lo).hull(Interval.point(cell.hi)))
        except Unresolved as exc:
            result = Cell(cell, "UNKNOWN", {}, {}, {}, str(exc))
        else:
            outer = conditional(signals, probes, observed, biases, False)
            inner = conditional(signals, probes, observed, biases, True)
            status = "OUT" if not feasible(outer) else "IN" if feasible(inner) else "UNKNOWN"
            result = Cell(cell, status, signals, outer, inner)
        refine = result.status == "UNKNOWN" or (future and result.status == "IN" and level < grid)
        if refine and level < depth and count + len(stack) + 2 <= 4095:
            mid = cell.mid()
            stack.extend([(Span(mid, cell.hi), level + 1), (Span(cell.lo, mid), level + 1)])
        else:
            leaves.append(result)
    outside = [c for c in leaves if c.status != "OUT"]
    inside = [c for c in leaves if c.status == "IN"]
    if not outside:
        status = "REJECTED"
    elif not inside or any(c.reason for c in outside):
        status = "UNRESOLVED"
    else:
        status = "ENCLOSED"
    return {
        "status": status,
        "parameter": str(variable),
        "depth": depth,
        "plan_depth": grid,
        "visited": count,
        "outer": merge(outside),
        "inner": merge(inside),
        "diameter": [str(width(inside)), str(width(outside))],
        "recommendation": recommend(outside, inside, future),
        "cells": [c.describe() for c in leaves],
    }
