"""Construct one damped sinusoid per channel with a common pair of poles.

The fit is heuristic. The final upper bound on the uniform error is exact.
"""

from fractions import Fraction as Q
from math import ceil, isqrt

from .cone import maximize
from .passive_models import check


def quantize(x):
    return Q(round(x * 10**8), 10**8)


def stable(a, b, *_):
    return 0 < b < 1 and a * a < 4 * b


def initial(p):
    # y(k+2) = a y(k+1) - b y(k). Use linear least squares only to seed the search.
    xx = xy = yy = xr = yr = Q(0)
    state = []
    for c in p.channels:
        s = p.series[c]
        state.extend(s[:2])
        for i, r in enumerate(s[2:]):
            x, y = s[i + 1], -s[i]
            xx += x * x
            xy += x * y
            yy += y * y
            xr += x * r
            yr += y * r
    det = xx * yy - xy**2
    if det:
        a, b = (xr * yy - yr * xy) / det, (yr * xx - xr * xy) / det
        if stable(a, b):
            return (a, b, *state)
        b = min(max(b, Q(1, 16)), Q(999, 1000))
        if stable(a, b):
            return (a, b, *state)
    return (Q(0), Q(3, 4), *state)


def run(params, j, length, derivative=False):
    a, b = params[:2]
    out = list(params[2 + 2 * j : 4 + 2 * j])
    grads = []
    if derivative:
        grads = [tuple(Q(i == 2 + 2 * j + t) for i in range(len(params))) for t in (0, 1)]
    while len(out) < length:
        if derivative:
            g = [a * x - b * y for x, y in zip(grads[-1], grads[-2], strict=True)]
            g[0] += out[-1]
            g[1] -= out[-2]
            grads.append(tuple(g))
        out.append(a * out[-1] - b * out[-2])
    return out, grads


def tangent(p, params, full):
    # Chebyshev fit to the linearized signal. Dual with 2n+1 constraints.
    n = len(params) if full else len(params) - 2
    cols = []
    obj = []
    for j, c in enumerate(p.channels):
        obs = p.series[c]
        y, g = run(params, j, len(obs), True)
        for v, m, u in zip(obs, y, g, strict=True):
            row = tuple(map(quantize, u[-n:]))
            opp = tuple(-x for x in row)
            cols.extend((row + opp + (1,), opp + row + (1,)))
            r = quantize(v - m)
            obj.extend((r, -r))
    sol = maximize(cols, [0] * (2 * n) + [1], obj)
    check(sol.feasible)
    return (Q(0),) * (len(params) - n) + tuple(sol.prices[i] - sol.prices[i + n] for i in range(n))


def error(p, params):
    return max(
        abs(v - y)
        for j, c in enumerate(p.channels)
        for v, y in zip(p.series[c], run(params, j, len(p.series[c]))[0], strict=True)
    )


def search(p):
    seed = initial(p)
    if not error(p, seed):
        return seed
    params = tuple(map(quantize, seed))
    if not stable(*params):
        params = (Q(0), Q(3, 4), *params[2:])
    best = error(p, params)
    for k in range(9):
        if not best:
            break
        delta = tangent(p, params, k > 0)
        for scale in (1, 2, 4, 8, 16, 32):
            trial = tuple(quantize(x + d / scale) for x, d in zip(params, delta, strict=True))
            if stable(*trial) and (score := error(p, trial)) < best:
                best, params = score, trial
                break
        else:
            if k:
                break
    return params


def refine(params, factor):
    """Choose the low-frequency branch at each halving. No new data used."""
    precision = 10**12

    def root(x):
        check(x > 0, "Не удалось разделить шаг")
        return Q(isqrt(int(x * precision**2)), precision)

    while factor > 1:
        b = root(params[1])
        a = root(params[0] + 2 * b)
        check(stable(a, b), "Не хватает точности для уменьшения шага")
        state = []
        for x, y in zip(params[2::2], params[3::2], strict=True):
            state.extend([x, Q(round((y + b * x) * precision / a), precision)])
        params = (a, b, *state)
        factor //= 2
    return params


def validate_grid(p, params):
    factor = p.fine["factor"]
    solution = refine(params, factor)
    result = {"parameters": list(map(str, solution))}
    for section in ("training", "future"):
        residuals = []
        for j, c in enumerate(p.channels):
            samples = p.fine["series"][c]
            out = run(solution, j, len(samples))[0]
            for i, (v, y) in enumerate(zip(samples, out, strict=True)):
                if (i < len(p.series[c]) * factor) == (section == "training"):
                    residuals.append((abs(y - v), c, i))
        if residuals:
            err, c, t = max(residuals)
            result[section] = {
                "count": len(residuals),
                "worst": [c, t],
                "upper": str(Q(ceil(err * 10**12), 10**12)),
                "inside": err <= p.error,
            }
    return result


def wave(p, saved):
    if not p.sinusoid:
        return None
    params = search(p) if saved is None else tuple(map(Q, saved["parameters"]))
    check(len(params) == 2 + 2 * len(p.channels) and stable(*params))
    err = error(p, params)
    tests = {}
    for label, c, t, y in p.tests:
        pred = run(params, p.channels.index(c), t + 1)[0][-1]
        item = {"value": str(pred)}
        if y is not None:
            item.update(residual=str(y - pred), inside=abs(y - pred) <= p.error)
        tests[label] = item
    return {
        "parameters": list(map(str, params)),
        "channels": list(p.channels),
        "upper": str(err),
        "inside": err <= p.error,
        "tests": tests,
        "fine": validate_grid(p, params) if p.fine else None,
    }
