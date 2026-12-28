"""Leading matter Hessian as the only source of masses, a conditional physical test."""

from fractions import Fraction as Q
from math import isqrt

from .budget import minimum_ratio
from .levels_models import number
from .mixing_bounds import Turn, rows
from .shield_modes import check


def direction(curvatures):
    """All coefficients of the first nonconstant matter term remain free.

    Each monomial has semidefinite Hessian of the same sign. Thus their
    sum is definite iff the collection can generate a definite form.
    """
    table = [tuple(map(Q, t["mean_hessian"])) for t in curvatures]
    a, b, c = (sum(col) for col in zip(*table, strict=True))
    trace = [(x - z, 2 * y) for x, y, z in table if x != z or y]
    check(all(x * z >= y * y and (x + z) * (a + c) > 0 for x, y, z in table))
    check(a * c >= b * b)
    if a * c == b * b:
        return {"kind": "singular"}
    if not trace:
        return {"kind": "isotropic"}
    x, y = trace[0]
    if any(x * v != y * u for u, v in trace):
        return {"kind": "unfixed"}
    return {
        "kind": "fixed",
        "axis": list(map(str, [x, y])),
        "diagonal_squared": str(y * y / (x * x + y * y)),
        "mixed_squared": str(x * x / (x * x + y * y)),
    }


def root_lower(x):
    cap = 10**24
    return Q(isqrt(x.numerator * cap**2 // x.denominator), cap)


def screen(orientation, probe, profile):
    check(
        isinstance(probe, dict)
        and {"data", "turn", "gain", "fraction"}
        <= probe.keys()
        <= {"data", "turn", "gain", "fraction", "ratio"}
    )
    turn = Turn.load(rows(probe["data"]), probe["turn"])
    g, f = map(number, (probe["gain"], probe["fraction"]))
    check(g > 0 and 0 < f <= 1)
    norm = max(abs(Q(x)) for x in profile["clock"])
    E = g * f * norm
    v = turn.beta / E
    # For rotation m²+n²=1 and frequency ratio r, the sharp factor squared
    # is 1+n²((r+1/r)²/4-1). With an unfixed axis use the full disk.
    kind = orientation["kind"]
    mixed = {
        "fixed": orientation.get("mixed_squared"),
        "isotropic": "0",
        "unfixed": "1",
        "singular": "0",
    }[kind]
    n2 = Q(mixed)
    meta = {
        "turn": turn.facts(),
        "energy": str(E),
        "norm": str(norm),
        "demand": str(v),
        "mixed_squared_upper": str(n2),
        "diagonal_fraction": str(f * v),
    }
    impossible = kind == "singular" or (not n2 and v > 1)
    if "ratio" in probe:
        r = number(probe["ratio"])
        check(r >= 1)
        amplification = ((r + 1 / r) / 2) ** 2 - 1
        bound = 1 + n2 * amplification
        impossible |= v * v > bound
        minimum = max(Q(0), v * v - 1) / amplification if amplification else None
        meta.update(
            ratio=str(r),
            maximum_squared=str(bound),
            mixed_squared_required=str(minimum) if minimum is not None else None,
        )
    if kind != "singular" and (v <= 1 or n2):
        y = Q(1) if v <= 1 else 1 + (v * v - 1) / n2
        root = root_lower(y)
        meta.update(
            ratio_lower=str(minimum_ratio(root)), factor_lower=str(root), factor_squared=str(y)
        )
    return meta | {"status": "refuted" if impossible else "unresolved"}
