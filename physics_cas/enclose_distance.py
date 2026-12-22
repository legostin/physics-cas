"""Hold out integrated distances when fitting a two-power positive expansion rate.

All arithmetic is rational, including directed bounds for square roots.
A lower certificate needs only two radial intervals and one distance.
An upper certificate evaluates every observation.
"""

from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import isqrt

from .drive_models import check

UNIT = 10**14


def inverse_root(p):
    # Enclose 100/sqrt(p).
    check(p > 0)
    n = isqrt(10000 * UNIT**2 * p.denominator // p.numerator)
    return n, n + 1


def integral(coef, powers, z, cells):
    a, b = coef
    i, j = powers
    check(0 <= i < j and min(a, b) >= 0 and a + b > 0 and z > 0 and cells > 0)
    h = z / cells
    left = 0
    for k in range(cells):
        x = 1 + h * (2 * k + 1) / 2
        left += inverse_root(a * x**i + b * x**j)[0]
    # P'/P <= j, P''/P <= j(j-1) for x>=1 and nonnegative coefficients.
    # Hence |(100/sqrt(P))''| <= f(1) * (3j^2/4 + j(j-1)/2).
    maximum = Q(inverse_root(a + b)[1], UNIT)
    derivative = maximum * Q(3 * j * j + 2 * j * (j - 1), 4)
    error = z * h * h * derivative / 24
    return h * left / UNIT - error, h * (left + cells) / UNIT + error


def evaluate(data, powers, factor, cells):
    i, j = powers
    check(0 <= i < j and factor >= 0 and len(data) >= 2)
    zs = [row[0] for row in data]
    check(0 < zs[0] and all(a < b for a, b in pairwise(zs)))
    radial = []
    for z, _, _, v, e in data:
        x = 1 + z
        check(v > factor * e and e > 0)
        radial.append(
            (
                x ** (j - i),
                10000 / ((v + factor * e) ** 2 * x**i),
                10000 / ((v - factor * e) ** 2 * x**i),
            )
        )
    # For any two bins l<r, the affine function P/x^i is bounded below
    # to their left by the line through the lower left and upper right limits.
    cuts = []
    minimum = []
    maximum = []
    for l, r in combinations(range(len(data)), 2):
        xl, yl, _ = radial[l]
        xr, _, yr = radial[r]
        b = (yr - yl) / (xr - xl)
        minimum.append(((radial[r][1] - radial[l][2]) / (xr - xl), l, r))
        maximum.append((b, l, r))
        a = yl - xl * b
        if min(a, b) >= 0 and a + b > 0:
            cuts.append((a + b, l, r, a, b))
    low, l, r = max(minimum)
    high, s, t = min(maximum)
    if low > high:
        return {
            "status": "excluded",
            "factor": str(factor),
            "slope_min": [str(low), l, r],
            "slope_max": [str(high), s, t],
        }
    if not cuts:
        return {"status": "unresolved", "factor": str(factor)}
    _, l, r, a, b = max(cuts)
    coefficient = (a, b)
    band = integral(coefficient, powers, zs[0], cells)
    need = data[0][1] - factor * data[0][2]
    result = {
        "factor": str(factor),
        "cells": cells,
        "pair": [l, r],
        "coefficients": list(map(str, coefficient)),
        "first": list(map(str, band)),
        "required": str(need),
    }
    if band[1] < need:
        return result | {"status": "excluded"}
    if not all(lo <= a + b * x <= hi for x, lo, hi in radial):
        return result | {"status": "unresolved"}
    intervals = [band] + [integral(coefficient, powers, z, cells) for z in zs[1:]]
    if all(
        m - factor * e <= lo <= hi <= m + factor * e
        for (_, m, e, _, _), (lo, hi) in zip(data, intervals, strict=True)
    ):
        return result | {"status": "witness", "distances": [list(map(str, p)) for p in intervals]}
    return result | {"status": "unresolved"}


def bracket(data, powers, step=Q(1, 1000), top=2000, cells=512):
    # Do not claim the proposed coefficients solve the minimax problem.
    # Only move endpoints with an actual separation or an attained fit.
    def bound(k):
        trials = []
        for pair in combinations(powers, 2):
            rec = evaluate(data, pair, k * step, cells)
            trials.append({"powers": list(pair), **rec})
        good = [t for t in trials if t["status"] == "witness"]
        state = (
            "witness"
            if good
            else "excluded"
            if all(t["status"] == "excluded" for t in trials)
            else "unresolved"
        )
        return {"factor": str(k * step), "status": state, "trials": trials}

    low, high = 0, top
    lower, upper = bound(low), bound(high)
    if lower["status"] != "excluded" or upper["status"] != "witness":
        return {"status": "unresolved", "initial": [lower, upper]}
    while high - low > 1:
        mid = (high + low) // 2
        result = bound(mid)
        if result["status"] == "excluded":
            lower, low = result, mid
        elif result["status"] == "witness":
            upper, high = result, mid
        else:
            break
    return {"status": "bracketed", "powers": list(powers), "lower": lower, "upper": upper}


def distance_study(spec):
    from .drive_models import integer
    from .passive_models import vector

    check(set(spec) == {"distances", "powers", "cells", "digits", "top"})
    rows = spec["distances"]
    check(isinstance(rows, list) and 2 <= len(rows) <= 24)
    data = [vector(row, 5) for row in rows]
    check(all(min(row) > 0 for row in data))
    powers = spec["powers"]
    check(isinstance(powers, list) and 2 <= len(powers) <= 9)
    check(sorted({integer(v, 0, 8) for v in powers}) == powers)
    step = Q(1, 10 ** integer(spec["digits"], 1, 7))
    top = integer(spec["top"], 1, 10**9)
    cells = integer(spec["cells"], 1, 16384)
    return bracket(data, powers, step, top, cells)
