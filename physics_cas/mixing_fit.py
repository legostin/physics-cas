"""Constructive search for a common two-mode trajectory. SciPy is only used to propose."""

import math

from .hierarchy_fit import compile_rows
from .levels_models import number
from .mixing_bounds import limits
from .mixing_cover import check
from .mixing_wave import evaluate, quadratures


def fit(data, law, settings, seed=0, steps=660):
    """Maximize the minimum simultaneous margin under a common calibration.

    Use the midpoint and two ends of each window in the optimizer. A rounded
    proposal is returned only after checking the full intervals independently.
    """
    import numpy as np
    from scipy.optimize import differential_evolution

    fields = ("slow", "fast", "share", "phase1", "phase2", "diagonal", "drift")
    check(isinstance(settings, dict) and settings.keys() == set(fields) | {"reference", "usage"})
    check(type(seed) is int and 0 <= seed < 2**32 and type(steps) is int and 1 <= steps <= 5000)
    reference = number(settings["reference"])
    usage = number(settings["usage"])
    period, energy = limits(law)
    bounds = [quadratures(settings[k]) for k in fields]
    check(0 < usage < 1 and energy > 0 and all(a <= b for a, b in bounds))
    check(0 < bounds[1][0] and bounds[1][1] <= bounds[0][0] and bounds[0][1] <= period)
    check(0 <= bounds[2][0] <= bounds[2][1] <= 1 and -1 <= bounds[5][0] <= bounds[5][1] <= 1)
    table = compile_rows(data)
    rows = [
        [float(t - reference), float((h - l) / 2), float(lo), float(hi)]
        for t, l, h, lo, hi, _, _ in table
    ]
    t, r, L, U = np.array(rows).T[:, :, None]
    cap = float(energy * usage)

    def margin(x, detail=False):
        T, P, s, h, k, m, d = x.reshape(7, -1)
        a, b = math.tau / T, math.tau / P
        p, q = np.sqrt(cap * s) / a, np.sqrt(cap * (1 - s)) / b
        X, Y = p * np.cos(a * t + h), q * np.cos(b * t + k)
        n = np.sqrt(1 - m * m)
        center = m * (X * X - Y * Y) / 2 + n * X * Y + d * t
        low, high = L - center, U - center
        for sign in (-1, 1):
            f = X * np.cos(a * r) - sign * p * np.sin(a * t + h) * np.sin(a * r)
            g = Y * np.cos(b * r) - sign * q * np.sin(b * t + k) * np.sin(b * r)
            value = m * (f * f - g * g) / 2 + n * f * g + d * (t + sign * r)
            low = np.maximum(low, L - value)
            high = np.minimum(high, U - value)
        l = low.max(axis=0)
        u = high.min(axis=0)
        if detail:
            return float((l[0] + u[0]) / 2)
        return l - u

    result = differential_evolution(
        margin,
        [(float(l), float(h)) for l, h in bounds],
        seed=seed,
        maxiter=steps,
        popsize=24,
        atol=1e-7,
        tol=1e-8,
        vectorized=True,
        updating="deferred",
        polish=False,
    )
    if result.fun > 0:
        return None
    T, P, s, h, k, m, d = map(float, result.x)

    def dec(value):
        return f"{value:.11f}"

    def pair(c, phase):
        return [dec(c * math.cos(phase)), dec(-c * math.sin(phase))]

    w = {
        "reference": str(reference),
        "slow": dec(T),
        "fast": dec(P),
        "p": pair(math.sqrt(cap * s) * T / math.tau, h),
        "q": pair(math.sqrt(cap * (1 - s)) * P / math.tau, k),
        "tangent": dec(m / (1 + math.sqrt(1 - m * m))),
        "offset": dec(margin(result.x, True)),
        "drift": dec(d),
    }
    candidate = {"wave": w, "law": law, "jump": 0}
    if evaluate(candidate | {"data": data})["status"] == "all":
        return candidate
    return None
