"""Fit one harmonic, construct sparse lower bounds and cover whole frequency bands."""

from fractions import Fraction as Q
from itertools import product
from re import fullmatch

from .dual_scale import check, integers, minimize
from .sweep_basis import score

# Exact axis vectors plus four points just inside the circle.
SIGNS = tuple(product((-1, 1), repeat=2))
AXES = ((1, 0), (0, 1), (-1, 0), (0, -1))
POLYGON = (*AXES, *((Q(7 * i, 10), Q(7 * j, 10)) for i, j in SIGNS))


def optimize(series, wave, vectors, sign):
    data = []
    for row, g in zip(series.rows, wave, strict=True):
        c = tuple((g.c * x + g.s * y) for x, y in vectors)
        base = series.basis(row)
        for side in (1, -1):
            data.append(
                (
                    tuple(side * t for t in base),
                    tuple(side * z + sign * g.error for z in c),
                    row.width,
                    side * row.value,
                )
            )
    return minimize(data, 1 + int(series.drift))


def combine(series, wave, solution):
    """Cancel all nuisance parameters and retain the two harmonic coefficients."""
    prices = solution.prices
    if not prices:
        check(not solution.scale)
        return (0, 0, 0, 0, 1)
    y = w = c = s = e = b = v = Q(0)
    for k, p in prices.items():
        j, side = divmod(k, 2)
        r, g = series.rows[j], wave[j]
        check(p >= 0)
        a = -p if side else p
        b += a
        v += a * r.t
        y += a * r.value
        w += p * r.width
        c += a * g.c
        s += a * g.s
        e += p * g.error
    check(not b and (not series.drift or not v) and w > 0 and y == solution.scale * w)
    _, cut = integers((c, s, e, y, w))
    return cut


def fit(series, wave, *, silent=False):
    rays = () if silent else POLYGON
    sol = optimize(series, wave, rays, -1)
    m, *v = sol.free
    a, b = (
        sum((ray[j] * x for x, ray in zip(sol.weights, rays, strict=True)), Q(0)) for j in range(2)
    )
    law = {"affine": [str(m), str(v[0]) if v else "0"], "wave": [str(a), str(b)]}
    cost = score(series, wave, law)
    check(Q(cost[1]) <= sol.scale)
    out = {"law": law, "cost": cost, "polygon": str(sol.scale)}
    if silent:
        _, _, _, h, w = combine(series, wave, sol)
        check(h == sol.scale * w and cost == [str(sol.scale)] * 2)
        out["contrast"] = [str(h), str(w)]
    return out


def necessary(series, wave):
    cuts = []
    for x, y in SIGNS:
        sol = optimize(series, wave, ((x, 0), (0, y)), 1)
        cut = combine(series, wave, sol)
        c, s, e, h, w = cut
        check(x * c + e <= 0 and y * s + e <= 0 and h == w * sol.scale)
        cuts.append(list(map(str, cut)))
    return cuts


def threshold(cuts):
    check(isinstance(cuts, list) and len(cuts) == 4)
    values = []
    for (x, y), row in zip(SIGNS, cuts, strict=True):
        check(isinstance(row, list) and len(row) == 5)
        check(all(isinstance(z, str) and len(z) <= 2048 and str(int(z)) == z for z in row))
        c, s, e, h, w = map(int, row)
        check(x * c + e <= 0 and y * s + e <= 0 and e >= 0 and h >= 0 and w > 0)
        values.append(Q(h, w))
    return min(values)


def cover(series, low, high, target, depth):
    """Bisect in frequency. Stop a cell only with a proof or a declared gap."""
    leaves = []
    calls = 0

    def visit(l, r, level):
        nonlocal calls
        calls += 1
        check(calls <= 1023, "Превышен предел разбиения диапазона")
        f = (r + l) / 2
        wave = series.design(f, (r - l) / 2)
        cuts = necessary(series, wave)
        if threshold(cuts) > target or l == r or level >= depth:
            leaves.append([str(l), str(r), *cuts])
            return
        visit(l, f, level + 1)
        visit(f, r, level + 1)

    visit(1 / high, 1 / low, 0)
    return leaves


def inspect(low, high, leaves, target):
    check(isinstance(leaves, list) and 1 <= len(leaves) <= 512)
    start = 1 / high
    bounds = []
    gaps = []
    for entry in leaves:
        check(isinstance(entry, list) and len(entry) == 6)
        check(
            all(
                isinstance(z, str) and fullmatch(r"[1-9]\d{0,1023}(/[1-9]\d{0,1023})?", z)
                for z in entry[:2]
            )
        )
        a, b = map(Q, entry[:2])
        check(
            a == start and (a < b or (a == b and low == high and len(leaves) == 1)) and b <= 1 / low
        )
        bound = threshold(entry[2:])
        bounds.append(bound)
        if bound <= target:
            gaps.append([str(1 / b), str(1 / a)])
        start = b
    check(start == 1 / low)
    return {
        "lower": str(min(bounds)),
        "cells": len(leaves),
        "gaps": gaps,
        "status": "unresolved" if gaps else "refuted",
    }


def forecast(series, probes, menu):
    baseline = fit(series, series.design(Q(0)), silent=True)
    ranks = {}
    detail = {}
    best = None
    for period in menu:
        wave = series.design(1 / period)
        res = fit(series, wave)
        key = str(period)
        value = Q(res["cost"][1])
        ranks[key] = str(value)
        if best is None or value < best[0]:
            best = (value, period, res)
        if period in probes:
            cuts = necessary(series, wave)
            check(threshold(cuts) <= value)
            detail[key] = res | {"lower": str(threshold(cuts)), "cuts": cuts}
    out = {"null": baseline, "scores": ranks, "probes": detail}
    if best is not None:
        _, period, res = best
        key = str(period)
        if key not in detail:
            cuts = necessary(series, series.design(1 / period))
            check(threshold(cuts) <= best[0])
            detail[key] = res | {"lower": str(threshold(cuts)), "cuts": cuts}
        out["picked"] = key
    return out


def open_forecast(series, r):
    key = r["picked"]
    candidate = r["probes"][key]
    train = Q(candidate["cost"][1])
    costs = score(series, series.design(1 / Q(key)), candidate["law"])
    baseline = score(series, series.design(Q(0)), r["null"]["law"])
    return {
        "cost": costs,
        "null": baseline,
        "period": key,
        "size": len(series.rows),
        "status": "refuted"
        if Q(costs[0]) > train
        else "inside"
        if Q(costs[1]) <= train
        else "unresolved",
        "comparison": "worse"
        if Q(costs[0]) > Q(baseline[1])
        else "better"
        if Q(costs[1]) < Q(baseline[0])
        else "unresolved",
    }
