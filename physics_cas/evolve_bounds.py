"""Control a true periodic trajectory by a rational reference pair of waves."""

from fractions import Fraction as Q
from math import ceil, comb

from .evolve_model import Box, root
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO, check
from .mixing_wave import Wave, norm2, quadratures


def approx(x):
    grid = 10**22
    return Q(round(x * grid), grid)


def up(x):
    grid = 10**30
    return Q(ceil(x * grid), grid)


def axes(model):
    """Use rational estimates only as trial frequencies. Recheck the residual."""
    a, b, c = ((v.lo + v.hi) / 2 for v in model.matrix)
    swap = a > c
    gap = root((a - c) ** 2 + 4 * b * b).lo
    tangent = approx(-2 * b / (gap + abs(a - c))) if gap else Q(0)
    fast2 = (a + c + gap) / 2
    slow2 = (a * c - b * b) / fast2

    def period(k):
        omega = root(k).hi
        return approx((TAU_LO + TAU_HI) / (2 * omega))

    slow, fast = period(slow2), period(fast2)
    check(slow >= fast > 0)
    return swap, tangent, slow, fast


def reference(model, initial):
    check(
        isinstance(initial, dict)
        and {"reference", "p", "q"} <= initial.keys() <= {"reference", "p", "q", "offset", "drift"}
    )
    swap, s, slow, fast = axes(model)
    d = {
        "reference": str(number(initial["reference"])),
        "slow": str(slow),
        "fast": str(fast),
        "tangent": str(s),
        "p": list(map(str, quadratures(initial["p"]))),
        "q": list(map(str, quadratures(initial["q"]))),
        "offset": str(number(initial.get("offset", 0))),
        "drift": str(number(initial.get("drift", 0))),
    }
    return d, Wave.load(d), swap, s


def reference_matrix(w, swap, s):
    r, q = 1 / w.slow**2, 1 / w.fast**2
    a, b, c = r + s**2 * q, s * (r - q), s**2 * r + q
    factor = Box(TAU_LO**2, TAU_HI**2).scale(1 / (1 + s * s))
    return tuple(factor.scale(e) for e in ((c, b, a) if swap else (a, b, c)))


def amplitude(v, period, horizon):
    return min(root(norm2(v)).hi, abs(v[0]) + abs(v[1]) * TAU_HI * horizon / period)


def envelope(w, swap, s, horizon):
    x = amplitude(w.p, w.slow, horizon)
    y = amplitude(w.q, w.fast, horizon)
    den = root(1 + s * s).lo
    r = up((x + abs(s) * y) / den)
    q = up((y + abs(s) * x) / den)
    return (q, r) if swap else (r, q)


def correction(d, x, y, h, n):
    return sum(comb(n, i) * x**i * y ** (n - i) * d[i + h] for i in range(n + 1))


def energy(model, w, delta, x, y):
    a, b, c = delta
    offset = a * x * x + 2 * b * x * y + c * y * y
    potential = correction(model.moments, x, y, 0, 4) / (12 * model.radius_sq)
    # 2(1-cos z) ≤ z², so for nonnegative coefficients the upper
    # bound needs only the frequency mismatch.
    lo = w.energy(TAU_LO) - offset - potential
    hi = w.energy(TAU_HI) + offset + (potential if model.signed else 0)
    lo, hi = -up(-lo), up(hi)
    status = "inside" if hi <= model.budget.lo else "outside" if lo > model.budget.hi else "open"
    return {
        "range": [str(lo), str(hi)],
        "status": status,
        "mismatch": str(up(offset)),
        "quartic": str(up(potential)),
    }


def certify(model, initial, horizon, padding, *, local=None):
    """Use the positive reference spectrum even for a different local Hessian.

    local may describe a signed potential with the constant removed. The
    caller supplies its absolute energy origin and checks the final budget.
    """
    horizon, padding = Q(horizon), Q(padding)
    check(horizon > 0 and padding > 0)
    shape, w, swap, s = reference(model, initial)
    separate = local is not None
    if separate:
        model = local
    base = reference_matrix(w, swap, s)
    delta = [up((p - v).absolute().hi) for p, v in zip(model.matrix, base, strict=True)]
    start = envelope(w, swap, s, Q(0))
    e = energy(model, w, delta, *start)
    a, b = envelope(w, swap, s, horizon)
    x, y = a + padding, b + padding
    d = model.moments
    p2 = model.radius_sq
    # Residual in X'' + K_ref X = F(X). All normalized Fourier modes
    # contribute globally bounded cubic remainders.
    f1 = up(delta[0] * x + delta[1] * y + correction(d, x, y, 1, 3) / (6 * p2))
    f2 = up(delta[1] * x + delta[2] * y + correction(d, x, y, 0, 3) / (6 * p2))
    # Rotate to the reference axes. The omitted divisor √(1+s²) ≥ 1.
    u, v = (f2, f1) if swap else (f1, f2)
    slow, fast = up(u + abs(s) * v), up(v + abs(s) * u)

    def propagate(r, T):
        return up(r * horizon * min(horizon / 2, T / TAU_LO))

    r1, r2 = propagate(slow, w.slow), propagate(fast, w.fast)
    distance = r1 + r2
    periodic = up(x * y * (x * x + y * y) / (6 * p2))
    harmonic = up((x + y) * distance)
    if separate:
        # Keep the growing slow residual out of the fast coordinate
        # except for the known rotation. Dropping its divisor is safe.
        du, dv = up(r1 + abs(s) * r2), up(r2 + abs(s) * r1)
        dx, dy = (dv, du) if swap else (du, dv)
        harmonic = up(y * dx + x * dy)
    r = {
        "reference": shape,
        "swap": swap,
        "mass_error": list(map(str, delta)),
        "linear_box": list(map(str, (a, b))),
        "tube": list(map(str, (x, y))),
        "force_error": list(map(str, (f1, f2))),
        "rotated": list(map(str, (slow, fast))),
        "mode_error": list(map(str, (r1, r2))),
        "energy": e,
        "distance": str(distance),
    }
    if separate:
        r["axis_error"] = list(map(str, (dx, dy)))
    if distance >= padding:
        return r | {"status": "open"}
    return r | {
        "status": "bounded",
        "readout_error": str(periodic),
        "motion_error": str(harmonic),
        "total_error": str(periodic + harmonic),
    }
