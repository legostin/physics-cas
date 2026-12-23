"""Recover a compact two-power response when a full fitted curve allows one."""

from fractions import Fraction as Q
from math import ceil

from .contrast import dot
from .index_fit import priors
from .index_models import SHAPES


def coefficients(rows, weights, gains, powers):
    """Smallest possible two coefficients, followed by safe rational rounding."""
    data = []
    for r in rows:
        l, h = dot(r.left, weights), dot(r.right, weights)
        if l <= 0:
            return None
        z = gains.get(r.group, Q(1))
        data.append((l, h, z * r.lo**2, z * r.hi**2))
    exact = tuple(max(y / h**k for _, h, y, _ in data) for k in powers)

    def passes(c):
        return all(
            min(x * l**k for x, k in zip(c, powers, strict=True)) <= v for l, _, _, v in data
        )

    if not passes(exact):
        return None
    for j in range(9):
        simple = tuple(Q(ceil(x * 10**j), 10**j) for x in exact)
        if passes(simple):
            return simple
    return exact


def compress(p, support, shape, rows, result):
    """Try an explicit law at rounded weights. Failure has no exclusion meaning."""
    if shape == "monotone" or result["status"] != "witness":
        return None
    powers = SHAPES[shape]
    base = tuple(Q(result["weights"][k]) for k in p.features)
    gains = {g: Q(s) for g, s in result.get("gains_squared", {}).items()}
    for j in range(10):
        weights = []
        for name, value in zip(p.features, base, strict=True):
            x = round(value, j) if j < 9 else value
            if name in p.bounds and name in support:
                l, h = p.bounds[name]
                x = min(h, max(l, x))
            weights.append(x)
        if any(
            dot(weights, c.row) < 0 or (c.strict and not dot(weights, c.row))
            for c in priors(p, support)
        ):
            continue
        c = coefficients(rows, weights, gains, powers)
        if c:
            return {
                "weights": dict(zip(p.features, map(str, weights), strict=True)),
                "gains_squared": {g: str(v) for g, v in gains.items()},
                "powers": list(powers),
                "coefficients": list(map(str, c)),
            }
    return None
