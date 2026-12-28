"""Bound an entire connected low-energy well, without specifying an orbit.

For a sector strip, divide the spectral coefficients by
J = (H/H0)^4 (lambda/lambda0)^(2*L-2) >= 1. The remaining coefficients
are monotone in both |D| and lambda. Coordinates use sqrt(J) X, so the
effective squared radius is J P^2. Time scales by sqrt(J) as well.
"""

from fractions import Fraction as Q
from math import ceil

from .evolve_bounds import correction
from .evolve_model import compile_model, root
from .levels_models import number
from .mixing_cover import check


def up(x):
    return Q(ceil(x * 10**24), 10**24)


def strip(spec, ends):
    src = spec["sector"]
    check(isinstance(src, dict) and "D" not in src)
    small, large = sorted(ends, key=abs)
    lower = compile_model({"sector": src | {"D": str(small)}})
    hi = number(spec["upper"])
    lo = number(src["scale"])
    check(hi >= lo and abs(small) > 1 and small * large > 0)
    upper = compile_model({"sector": src | {"scale": str(hi), "D": str(large)}})
    L = lower.details["first"]
    check(upper.details["first"] == L and L >= 1)
    divisor = (hi / lo) ** (2 * L - 2)
    corner = lower if small == large else compile_model({"sector": src | {"D": str(large)}})
    return lower, corner, upper, divisor, number(src["response"])


def well(model, region=None):
    a, b, c = model.matrix
    cross = b.absolute().hi
    k = (a.lo - cross**2 / c.lo, c.lo - cross**2 / a.lo)
    E = model.budget.hi
    if region is not None:
        check(isinstance(region, list) and len(region) == 2)
        x, y = map(number, region)
        check(x > 0 and y > 0)
        return {"status": "assumed", "limits": [str(x), str(y)]}

    # A rectangle with squared semi-axes h E/k_i. Try h in [1,2].
    # With no rounding the barrier margin is h E - E - h² R(1).
    # If the midpoint h=2 fails there is no certified starting interval.
    def trial(h):
        x, y = (up(root(h * E / v).hi) for v in k)
        cost = up(correction(model.moments, x, y, 0, 4) / (12 * model.radius_sq))
        level = min(x * x * k[0], y * y * k[1])
        return level - cost > E, {
            "kappa": list(map(str, k)),
            "factor": str(h),
            "limits": [str(x), str(y)],
            "level": str(level),
            "defect": str(cost),
        }

    ok, res = trial(Q(2))
    if not ok:
        return res | {"status": "open"}
    left, right = Q(1), Q(2)
    for _ in range(16):
        mid = (left + right) / 2
        ok, item = trial(mid)
        if ok:
            right, res = mid, item
        else:
            left = mid
    return res | {"status": "trapped"}


def guard(spec, ends):
    if "quadratic" in spec:
        d = spec["quadratic"]
        check(isinstance(d, dict) and d.keys() == {"response", "energy"})
        R, E = map(number, (d["response"], d["energy"]))
        check(R > 0 and E > 0 and spec["exposure"] == "same")
        return {
            "well": {"status": "global"},
            "energy": str(E),
            "response": str(R),
            "curvature": str(E),
            "product": "0",
            "clock": None,
            "loss": "0",
            "variation": "0",
        }
    if "finite" in spec:
        lower = corner = upper = compile_model({"finite": spec["finite"]})
        scale = Q(1)
        R = number(spec["response"])
        check(R > 0 and not lower.signed, "Нужны неотрицательные веса спектра")
    else:
        lower, corner, upper, scale, R = strip(spec, ends)
    trap = well(lower, spec.get("region"))
    E = lower.budget.hi
    out = {
        "well": trap,
        "energy": str(E),
        "response": str(R),
        "lower": lower.record(),
        "corner": corner.record(),
        "upper": upper.record(),
        "divisor": str(scale),
    }
    if trap["status"] == "open":
        return out
    x, y = map(Q, trap["limits"])
    return out | estimates(lower, corner, upper, scale, x, y)


def estimates(lower, corner, upper, scale, x, y):
    """Curvature and readout bounds in a supplied rectangle."""
    E = lower.budget.hi
    p = lower.radius_sq
    # After division by J and multiplication by P_min²/P², every
    # nonnegative term is a multiple of v^n with v=lambda², n>=-1
    # (also expand the exponential). Each power lies below its secant.
    # All terms use the SAME interpolation weights, so the larger
    # endpoint of the sum suffices.
    divisor = scale * upper.radius_sq / p
    d = tuple(max(a, b / divisor) for a, b in zip(corner.moments, upper.moments, strict=True))
    # Cauchy-Schwarz, sin²(t) ≤ 2(1-cos(t)), and the energy cap.
    fx, fy = (up(root(E * m.hi / scale).hi) for m in upper.matrix[::2])
    ax, ay = (
        up(root(E * max(a.hi, b.hi / divisor)).hi)
        for a, b in zip(corner.matrix[::2], upper.matrix[::2], strict=True)
    )
    quartic = up(correction(d, x, y, 0, 4) / (12 * p))
    # The signed difference of the two nonnegative Taylor errors for
    # X·grad V and 2V is bounded by twice the quartic majorant.
    dx = up(2 * x * (x * x + 3 * y * y) / (3 * p))
    dy = up(2 * y * (y * y + 3 * x * x) / (3 * p))
    bound = up(E + 2 * quartic + dx * ax + dy * ay)
    # product bounds |u_1 u_2 - z|. clock bounds |z''|.
    return {
        "force": list(map(str, (fx, fy))),
        "weighted_force": list(map(str, (ax, ay))),
        "quartic": str(quartic),
        "gradient": list(map(str, (dx, dy))),
        "curvature": str(bound),
        "loss": str(up((x * x + y * y) / (2 * p))),
        "variation": str(up(x * y * (x + y) * root(E).hi / p)),
        "product": str(up(x * y * (x * x + y * y) / (2 * p))),
        "clock": str(up(E + x * fy + y * fx)),
    }
