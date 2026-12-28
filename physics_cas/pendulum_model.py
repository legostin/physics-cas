"""Invert the leading oscillator frequency, retaining all other Fourier forces."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

from . import exposure
from .casimir_shells import check, relative, upper
from .evolve_model import coupling, root
from .exposure_regimes import Clock
from .exposure_spectrum import compile_spectrum, estimates
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO
from .mixing_wave import norm2
from .pendulum_wave import Wave
from .radiative import interval
from .vacuum_series import Box


@dataclass(frozen=True)
class Trial:
    model: dict
    clock: Clock
    wave: Wave
    scale: Box
    K: Box
    mass: Box
    count: int
    H: Q
    horizon: Q
    padding: Q
    balanced: bool


def prepare(spec):
    keys = {
        "source",
        "pick",
        "momentum_ev",
        "multiplicity",
        "matter_ev",
        "period",
        "initial",
        "padding",
        "horizon",
        "balance",
    }
    check(isinstance(spec, dict) and keys <= spec.keys() <= keys | {"channels"})
    src = spec["source"]
    samples, t, _, _ = exposure.setup(src)
    pick = spec["pick"]
    check(isinstance(pick, list) and all(type(u) is int for u in pick))
    selected = [row for row in samples if row["id"] == pick]
    check(len(selected) == 1, "Геометрия вне выбранной серии")
    model = selected[0]
    n = model["dimension"]
    g = spec["multiplicity"]
    if g == "graviton":
        g = (n + 4) * (n + 1) // 2
    check(type(g) is int and 1 <= g * src["source"]["sign"] <= 10**9)
    mass = interval(spec["momentum_ev"])
    check(0 < mass.lo <= mass.hi <= 10**20 and abs(g) * mass.lo**4 >= number(src["mass_ev"]) ** 4)
    H, period, pad, T = (number(spec[k]) for k in ("matter_ev", "period", "padding", "horizon"))
    check(0 <= H <= number(src["matter_ev"]) and period > 0 and pad > 0 and T > 0)
    wave = Wave.parse(spec["initial"], period, Q(1))
    K = coupling(number(src["gravity"])) * mass.power(4).scale(abs(g))
    check(type(spec["balance"]) is bool)
    return Trial(model, t, wave, t.scale, K, mass, abs(g), H, T, pad, spec["balance"])


def tune(tr, s):
    """For every admissible mass, bracket a root in λ by continuity.

    The exact first Fourier coefficient (of formal degree four) is continuous
    and positive on the input interval. Only endpoint signs are required.
    """
    if s["status"] != "bounded" or not s["axis"] or all(s["axis"]) or s["d"] != 4:
        return {"status": "open", "by": "shape"}
    w = tr.wave
    m = sum(map(abs, s["axis"]))
    S = tr.clock.signal
    A = norm2(w.amplitude)
    z = Q(m * m, 8) * A / S if tr.balanced else Q(0)
    base = interval(s["modes"][0]["value"])
    coefficient = relative(tr.K * base.scale(m * m))
    omega = Box(TAU_LO / w.period, TAU_HI / w.period)
    x = root(omega.lo**2 / coefficient.hi + z).lo
    y = root(omega.hi**2 / coefficient.lo + z).hi
    if not (tr.scale.lo <= x <= y <= tr.scale.hi and x * x > z):
        return {"status": "open", "by": "scale"}
    radius = relative(Box(x, y) * root(S))
    # Use a simple grid for the reference readout only.
    center = max(radius.lo, min(radius.hi, Q(round((radius.lo + radius.hi) * 10**12 / 2), 10**12)))
    if radius.lo <= 0:
        return {"status": "open", "by": "radius"}
    return {
        "status": "bracket",
        "frequency": m,
        "axis": int(not s["axis"][0]),
        "coefficient": coefficient.record(),
        "shift": str(z),
        "scale": [str(x), str(y)],
        "radius": radius.record(),
        "center": str(center),
        "omega": omega.record(),
    }


def forces(tr, s, y):
    c = estimates(s, y, Q(1, 8), Q(5, 2), Q(1, 4))
    if c is None:
        c = estimates(s, y, Q(1, 10), Q(9, 5), Q(1, 8))
    if c is None:
        return None
    weight = (tr.H / tr.mass.lo) ** 4 / tr.count
    # |k|>=1 for each nonconstant harmonic, so the first moment
    # also bounds the sum of absolute coefficients.
    extra = tr.clock.background[0] * weight * y ** (tr.clock.order - 5)
    mass = Q(s["rest"]["mass"]) * y + extra
    for v in s["modes"][1:]:
        mass += max(abs(Q(k)) for k in v["value"])
    u = tr.K.hi * root(tr.clock.signal).hi * y**4
    return {
        "fast": str(upper(u * (c["fx"] + extra))),
        "slow": str(upper(u * (c["fy"] + extra))),
        "tail": str(upper(4 * tr.K.hi * tr.clock.signal * y**5 * mass)),
        "weight": str(weight),
        "matter": str(upper(extra)),
        "well": [str(c[k]) for k in ("kx", "ky")],
    }


def calibrate(tr, source):
    def spectrum(lam):
        return compile_spectrum(
            tr.model, lam.power(2), source["source"]["sign"], source["cut"], source["stop"]
        )

    first = spectrum(tr.scale)
    coarse = tune(tr, first)
    if coarse["status"] == "open":
        return coarse
    s = spectrum(interval(coarse["scale"]))
    narrow = tune(tr, s)
    if narrow["status"] == "open":
        return narrow
    x, y = map(Q, narrow["scale"])
    a, b = map(Q, coarse["scale"])
    if not (a <= x <= y <= b):
        # Even a one-grid-unit escape would invalidate the new envelopes.
        narrow = coarse
        s = first
        x, y = a, b
    force = forces(tr, s, y)
    if force is None:
        return {"status": "open", "by": "well"}
    return {
        "status": "tuned",
        "coarse": coarse,
        "matched": narrow,
        "forces": force,
        "strength": tr.K.record(),
        "multiplicity": tr.count,
    }


def orbit(tr, tuned):
    m = tuned["matched"]
    a, b = map(Q, m["radius"])
    w = replace(tr.wave, radius=Q(m["center"]))
    T = tr.horizon
    u, v = map(Q, m["omega"])
    shift = Q(m["shift"])
    l = Q(m["scale"][0])
    linear = upper(v * v / (1 - shift / l**2))
    norm = norm2(w.amplitude)
    A = root(norm).hi
    U = upper(A + tr.padding)
    c = Q(m["frequency"]) / a
    # The Chebyshev identity 4x^3-3x bounds the leading cubic
    # residual for a frequency corrected at the trial amplitude.
    cubic = U**3 / 4 + 3 * (U**2 - norm) * U / 4 if tr.balanced else U**3
    residual = linear * c**2 * cubic / 6
    if tr.balanced:
        residual += linear * c**4 * U**5 / 120
    corrections = tuned["forces"]
    fast = upper(residual + Q(corrections["fast"]))
    slow = Q(corrections["slow"])
    dx = upper(fast * T * min(T / 2, 1 / u))
    dy = upper(slow * T * T / 2)
    x, y = w.amplitude
    p, q = w.slow
    # Even the line from the origin to the initial state is allowed
    # under this positive upper bound for the absolute potential.
    initial = upper(linear * x * x + v * v * y * y + q * q + Q(corrections["tail"]))
    every = upper(linear * norm + q * q + Q(corrections["tail"]))
    limit = tr.clock.energy * TAU_LO / TAU_HI
    tests = {
        "reference": w.record(),
        "linear_sq": str(linear),
        "amplitude": str(A),
        "tube": str(U),
        "residual": str(upper(residual)),
        "force": str(fast),
        "fast_error": str(dx),
        "slow_error": str(dy),
        "energy": str(initial),
        "phase_energy": str(every),
        "budget": str(limit),
    }
    if dx >= tr.padding or initial > limit:
        return tests | {"status": "open", "by": "padding" if dx >= tr.padding else "energy"}
    Y = abs(p) + abs(q) * T
    scale_error = max(abs(w.radius - a), abs(w.radius - b))
    # d(P sin(Y/P))/dP = sin u - u cos u, bounded by |u|^3/3
    # after integrating u sin u. No small-angle assumption on Y.
    drift = upper(scale_error * min((Y / a) ** 3 / 3, 1 + Y / a))
    fast_err = upper(min(b, Y + dy) * (dx + U**3 / (6 * a * a)))
    slow_err = upper(A * (dy + drift))
    return tests | {
        "status": "bounded",
        "scale_error": str(drift),
        "tube_slow": str(upper(Y + dy)),
        "fast_signal": str(fast_err),
        "slow_signal": str(slow_err),
        "total_error": str(fast_err + slow_err),
        "max_signal": str(upper(A * w.radius + fast_err + slow_err)),
    }
