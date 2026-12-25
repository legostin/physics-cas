"""Sharp absolute error for a new fractional-linear probe on a closed line of actions."""

from fractions import Fraction as Q

import sympy as sp

from .contrast import dot
from .latent_fit import strings
from .orbit_design import realize
from .orbit_models import check


def contrast(p, ref, s):
    return tuple(u - v for u, v in zip(p.charges[ref], p.charges[s], strict=True))


def complete(p, ref, x):
    return {s: 1 - dot(contrast(p, ref, s), x[:-1]) / x[-1] for s in p.charges}


def error(a, b, c, d, lo, hi, e):
    """For (a*t+b)/(c*t+d), the flattest end gives the longest overlap."""
    k = abs(a * d - b * c)
    m, big = sorted((c * lo + d, c * hi + d))
    check(m > 0 and hi > lo and e >= 0)
    threshold = k * (hi - lo) / (2 * m * big)
    if e >= threshold:
        left, right = lo, hi
    else:
        width = 2 * e * big**2 / (k + 2 * e * big * abs(c))
        left, right = (hi - width, hi) if c >= 0 else (lo, lo + width)
    answers = [(a * x + b) / (c * x + d) for x in (left, right)]
    check(lo <= left <= right <= hi and abs(answers[1] - answers[0]) <= 2 * e)
    if e < threshold:
        check(abs(answers[1] - answers[0]) == 2 * e)
    return {
        "coefficients": strings((a, b, c, d)),
        "threshold": str(threshold),
        "error": str(e),
        "radius": str((right - left) / 2),
        "ends": strings((left, right)),
        "common": str(sum(answers) / 2),
    }


def response(p, ref, r, base, drift):
    a = tuple(map(Q, r.band.row))
    diff = contrast(p, ref, r.source)
    c, d = drift[-1], base[-1]
    # f = (u*t+v)(w*t+y)/(c*t+d). Recognize affine functions too.
    u, v = dot(a, drift[:-1]), dot(a, base[:-1])
    w, y = c - dot(diff, drift[:-1]), d - dot(diff, base[:-1])
    if not u * w:
        return u * y + v * w, v * y, c, d
    if c and w * d == c * y:
        return u * w / c, v * w / c, Q(0), Q(1)
    if c and u * d == c * v:
        return w * u / c, y * u / c, Q(0), Q(1)
    return None


def resolve(p, ref, readings, ratios, data, ranges, proof):
    left = p.budget - sum(p.costs.get(k, 0) for k in data)
    extra = {k: r for k, r in p.table.probes.items() if k not in data and p.costs[k] <= left}
    if not extra:
        return {}
    matrix = [a + (Q(0),) for _, a, y in readings]
    rhs = [y / ratios[s] for s, _, y in readings]
    for s, v in ratios.items():
        if s != ref:
            matrix.append(contrast(p, ref, s) + (v - 1,))
            rhs.append(Q(0))
    a = sp.Matrix(matrix)
    if a.rank() != a.cols - 1:
        return {}
    out = {}
    for k, r in p.table.targets.items():
        spans = ranges[k]
        if len(spans) != 1 or not all(spans[0]["closed"]):
            continue
        lo, hi = map(Q, spans[0]["ends"])
        if lo == hi:
            continue
        goal = tuple(ratios[r.source] * Q(v) for v in r.band.row) + (Q(0),)
        # Parametrize by the target itself. Exact projection guarantees
        # there is a physical solution for every point of this interval.
        basis = a.col_join(sp.Matrix([goal]))
        result = basis.gauss_jordan_solve(sp.Matrix([[q, 0] for q in rhs] + [[0, 1]]))[0]
        b, h = (tuple(map(Q, result[:, i])) for i in range(2))
        candidates = {}
        for key, row in extra.items():
            coeff = response(p, ref, row, b, h)
            if not coeff:
                continue
            pick = error(*coeff, lo, hi, Q(row.band.hi))
            models = []
            for v in map(Q, pick["ends"]):
                point = tuple(x + v * y for x, y in zip(b, h, strict=True))
                gains = complete(p, ref, point)
                check(all(gains[j] == q for j, q in ratios.items()))
                check(all(gains[j] * dot(w, point[:-1]) == y for j, w, y in readings))
                pred = gains[row.source] * dot(tuple(map(Q, row.band.row)), point[:-1])
                check(abs(pred - Q(pick["common"])) <= Q(row.band.hi))
                model = realize(p, ref, point[:-1], point[-1], gains)
                if proof:
                    proof.model(p, point[:-1], model, gains)
                models.append(model)
            candidates[key] = pick | {"models": models}
        if candidates:
            out[k] = {
                "base": strings(b),
                "drift": strings(h),
                "probes": candidates,
                "skipped": sorted(extra.keys() - candidates.keys()),
                "best": min(candidates, key=lambda j: (Q(candidates[j]["radius"]), p.costs[j], j)),
            }
    return out
