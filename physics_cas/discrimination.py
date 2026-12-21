"""Discriminate unions of affine families with independently fitted nuisance parameters."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd, lcm

from .contrast import Limit, dot, minimax


@dataclass(frozen=True)
class Corner:
    cell: int
    point: tuple
    values: tuple
    radii: tuple


def corners(cells, probes, inside):
    points = []
    for i, cell in enumerate(cells):
        if cell.reason:
            continue
        signals = [cell.signals[p.name] for p in probes]
        radii = tuple(
            Q(p.error) + (-1 if inside else 1) * Q(f.error)
            for p, f in zip(probes, signals, strict=True)
        )
        for x in cell.inner if inside else cell.outer:
            points.append(Corner(i, tuple(map(Q, x)), tuple(Q(f.value(x)) for f in signals), radii))
    return points


def payoff(v, indices, scale, sign, inside):
    """Payoffs add to both signed gaps per probe, plus inner nonemptiness conditions."""
    out = []
    for i in indices:
        a, r, d = v.values[i] * sign, v.radii[i], scale[i]
        out.extend(((a - r) / (2 * d), (-a - r) / (2 * d)))
        if inside:
            out.extend((-r / d, Q(0)) if sign == 1 else (Q(0), -r / d))
    return tuple(out)


def average(points, weights):
    if len({p.cell for p in points}) != 1:
        return None
    return Corner(
        points[0].cell,
        tuple(dot(weights, row) for row in zip(*(p.point for p in points), strict=True)),
        tuple(dot(weights, row) for row in zip(*(p.values for p in points), strict=True)),
        points[0].radii,
    )


def sample(a, b, probes, extra=Q(0)):
    shared = {}
    conflicts = []
    for i, p in enumerate(probes):
        pad = extra * (Q(p.error) or Q(1))
        v, w = a.values[i], b.values[i]
        s, t = a.radii[i] + pad, b.radii[i] + pad
        lo, hi = max(v - s, w - t), min(v + s, w + t)
        if lo <= hi:
            shared[p.name] = str((lo + hi) / 2)
        else:
            conflicts.append(p.name)
    return {
        "points": [{"cell": v.cell, "values": list(map(str, v.point))} for v in (a, b)],
        "readings": shared,
        "must_include_one_of": conflicts,
    }


def score(points, weights):
    lower, upper = [], []
    for p in points:
        center = dot(weights, p.values)
        radius = dot(tuple(map(abs, weights)), p.radii)
        lower.append(center - radius)
        upper.append(center + radius)
    return min(lower), max(upper)


def primitive(row):
    factor = lcm(*(x.denominator for x in row))
    ints = [int(x * factor) for x in row]
    div = gcd(*ints)
    return tuple(Q(x // div) for x in ints)


def rule(left, right, probes, indices, scale, solution):
    """Simplify the contrast only after verifying its actual strict margin."""
    weights = [Q(0)] * len(probes)
    prices = solution.prices
    for j, i in enumerate(indices):
        weights[i] = (prices[2 * j] - prices[2 * j + 1]) / (2 * scale[i])
    norm = max(map(abs, weights))
    if not norm:
        raise ArithmeticError("Пустая разделяющая комбинация")
    for cap in (16, 256, 10000, None):
        row = primitive(tuple((w / norm).limit_denominator(cap) if cap else w for w in weights))
        a, b = score(left, row), score(right, row)
        separation = a[0] - b[1]
        margin = separation / (2 * dot(tuple(map(abs, row)), scale))
        if margin > 0 and margin >= solution.gap * Q(99, 100):
            cost = 2 * dot(tuple(map(abs, row)), tuple(Q(p.error) for p in probes))
            return {
                "cells": [sorted({p.cell for p in pts}) for pts in (left, right)],
                "weights": {p.name: str(w) for p, w in zip(probes, row, strict=True) if w},
                "scores": [list(map(str, a)), list(map(str, b))],
                "gap": str(separation),
                "error_scale": str(1 + separation / cost) if cost else "oo",
            }
    raise ArithmeticError("Не подтверждено строгое разделение")


def split(points):
    """Split on a cell boundary. Never count a mixture of distinct cells as a fit."""
    groups = sorted({p.cell for p in points})
    if len(groups) < 2:
        raise ArithmeticError("Нельзя разделить одну ячейку")
    cut = groups[len(groups) // 2]
    return [p for p in points if p.cell < cut], [p for p in points if p.cell >= cut]


@dataclass
class Budget:
    limit: int
    games: int = 0
    columns: int = 0

    def play(self, a, b):
        if self.games >= self.limit:
            raise Limit("Исчерпан лимит задач разделения")
        self.games += 1
        solution = minimax(a, b)
        self.columns += solution.columns
        return solution


def compare(left, right, probes, selected, inner, budget, *, explain=False, closest=False):
    """Return a common outcome, or cover the product by disjointness certificates.

    When closest=True, minimize the proportional increase in future error bars
    required to exhibit a genuine inner collision. All selected errors must be positive.
    """
    indices = [i for i, p in enumerate(probes) if p.name in selected]
    if closest and (not inner or not indices or any(probes[i].error <= 0 for i in indices)):
        raise ValueError("Для порога нужны положительные ошибки и внутренние области")
    if inner and not closest:
        left = [p for p in left if all(p.radii[i] >= 0 for i in indices)]
        right = [p for p in right if all(p.radii[i] >= 0 for i in indices)]
    if not left or not right:
        return None, []
    if not indices:
        return sample(left[0], right[0], probes), []
    scale = tuple(Q(p.error) or Q(1) for p in probes)
    rows_a = {id(p): payoff(p, indices, scale, 1, inner) for p in left}
    rows_b = {id(p): payoff(p, indices, scale, -1, inner) for p in right}
    pending = [(left, right)]
    best = None
    rules = []
    while pending:
        a, b = pending.pop()
        solution = budget.play([rows_a[id(v)] for v in a], [rows_b[id(v)] for v in b])
        if closest:
            if best and solution.gap >= best[0]:
                continue
        elif solution.gap > 0:
            if explain and not inner:
                rules.append(rule(a, b, probes, indices, scale, solution))
            continue
        # The minimizer supplies convex weights on vertex pairs. Within a
        # single cell both the old-data constraints and predictions are affine.
        weights = [q for _, _, q in solution.mix]
        p = average([a[i] for i, _, _ in solution.mix], weights)
        q = average([b[j] for _, j, _ in solution.mix], weights)
        if p and q:
            extra = max(Q(0), solution.gap) if closest else Q(0)
            hit = sample(p, q, probes, extra)
            if selected.intersection(hit["must_include_one_of"]):
                raise ArithmeticError("Не подтверждено общее показание")
            if not closest:
                return hit, []
            hit["error_scale"] = str(1 + extra)
            hit["readings"] = {k: v for k, v in hit["readings"].items() if k in selected}
            del hit["must_include_one_of"]
            best = extra, hit
        elif not p and (q or len(a) >= len(b)):
            pending.extend((part, b) for part in split(a))
        else:
            pending.extend((a, part) for part in split(b))
    return (best[1] if best else None), rules
