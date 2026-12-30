"""Compare two exact clock trajectories on a common calibration root."""

from fractions import Fraction as Q

from .casimir_bounds import exp_interval
from .casimir_shells import check, relative
from .evolve_model import point, root
from .exposure_spectrum import compile_spectrum
from .levels_models import number
from .pendulum_model import calibrate, orbit, prepare
from .pendulum_wave import radians
from .radiative import interval
from .twins_sign import quotient
from .vacuum_series import Box


def up(x):
    return relative(point(x)).hi


def angle(t):
    mid = (t.lo + t.hi) / 2
    c, s, e = radians(mid)
    d = e + (t.hi - t.lo) / 2
    return Box(c - d, c + d), Box(s - d, s + d)


def power(v, k):
    if k % 2:
        return Box(v.lo**k, v.hi**k)
    return v.absolute().power(k)


def acceleration(w, P, gain, value, diff):
    """Difference of optical second derivatives at the common initial state."""
    inv = Box(1 / P.hi, 1 / P.lo)
    x, y = inv.scale(w.amplitude[0]), inv.scale(w.slow[0])
    cx, sx = angle(x)
    cy, sy = angle(y)
    c, s = angle(x.scale(2))
    b, t = angle(y.scale(10))
    # C+ − C− = common * sin^5(2x) sin(10y) R. The two derivatives
    # of R are only bounded, with no independence assumption.
    dx = power(s, 4) * c * t * value.scale(10) + power(s, 5) * t * diff
    dy = power(s, 5) * (b * value.scale(10) + t * diff)
    out = relative((cx * sy * dx + sx * cy * dy) * P * gain.scale(-1))
    return {
        "x": relative(x).record(),
        "y": relative(y).record(),
        "dx": relative(dx).record(),
        "dy": relative(dy).record(),
        "signal": out.record(),
        "separated": out.lo * out.hi > 0,
    }


def variation(tr, m, lam, tube, spec, linear):
    """Lipschitz matrix after removing the common harmonic fast oscillator."""
    src = spec["source"]
    s = compile_spectrum(tr.model, lam.power(2), src["source"]["sign"], src["cut"], src["stop"])
    check(s["axis"] == [8, 0] and s["d"] == 4 and s["e"] == 5)
    # All harmonics except the common fast term, including both tails.
    a = lam.hi
    extra = tr.clock.background[1] * (tr.H / tr.mass.lo) ** 4 * a ** (tr.clock.order - 5) / tr.count
    rest = {k: Q(s["rest"][k]) * a + extra for k in ("xx", "xy", "yy")}
    for row in s["modes"][1:]:
        i, j = map(abs, row["wave"])
        check(row["degree"] == 5)
        for k, v in zip(("xx", "xy", "yy"), (i * i, i * j, j * j), strict=True):
            rest[k] += max(abs(Q(z)) for z in row["value"]) * v
    h = tr.K.hi * a**3
    detune = Q(m["shift"]) / lam.lo**2
    radius = Q(m["radius"][0])
    soft = linear * max(detune, (m["frequency"] * tube / radius) ** 2 / 2)
    return [up(h * rest["xx"] + soft), up(h * rest["xy"]), up(h * rest["yy"])]


def close(r, t, u, v, w, a, b):
    """Solve X≤r(uX+vY+a), Y≤t(vX+wY+b), with independent positive kernels."""
    check(min(r, t, u, v, w, a, b) >= 0)
    p = 1 - r * u
    q = 1 - t * w
    delta = p * q - r * t * v * v
    out = {
        "kernels": [str(r), str(t)],
        "lipschitz": list(map(str, (u, v, w))),
        "forcing": list(map(str, (a, b))),
        "det": str(delta),
    }
    if min(p, q, delta) <= 0:
        return out | {"status": "open"}
    x = up(r * (a * q + t * v * b) / delta)
    y = up(t * (b * p + r * v * a) / delta)
    return out | {"status": "bounded", "fields": [str(x), str(y)]}


def branch(spec):
    tr = prepare(spec)
    z = calibrate(tr, spec["source"])
    if z["status"] != "tuned":
        return None
    o = orbit(tr, z)
    return (tr, z["matched"], o) if o["status"] == "bounded" else None


def compare(source, ids, days, depth, cut):
    check(len(ids) == 2)
    trials = [source | {"pick": p} for p in ids]
    data = [branch(s) for s in trials]
    if any(row is None for row in data):
        return {"status": "open", "by": "calibration"}
    (tr, m, o), (tr2, m2, o2) = data
    check(tr.K == tr2.K and tr.clock.signal == tr2.clock.signal and tr.wave == tr2.wave)
    if m != m2 or m["axis"] != 0 or m["frequency"] != 8:
        return {"status": "open", "by": "frame"}
    t = tr.horizon if days == "full" else number(days)
    check(0 < t <= tr.horizon)
    lam = interval(m["scale"])
    P = interval(m["radius"])
    tube = max(Q(o["tube"]), Q(o2["tube"]))
    # The common laws of motion were calibrated with the same order-4 coefficient.
    # The fifth-order difference has the exact amplitude b^5 exp(-10 λ²).
    b = lam * Box(root(Q(1, 5) - lam.hi**2 / 4).lo, root(Q(1, 5) - lam.lo**2 / 4).hi)
    delta = up(max(b.hi, 2 * lam.hi**2))
    law = quotient(20, 5, delta, cut, depth)
    value = interval(law["value"])
    slope = 2 * Q(law["slope"])
    diff = Box(-slope, slope)
    coefficient = tr.K * Box(root(tr.clock.signal).lo / lam.hi, root(tr.clock.signal).hi / lam.lo)
    gain = coefficient * b.power(5) * exp_interval(lam.power(2).scale(-10))
    sign = source["source"]["source"]["sign"]
    acc = acceleration(tr.wave, P, gain.scale(sign), value, diff)
    alpha = min(Q(1), 2 * tube / P.lo)
    x = up(gain.hi * alpha**4 * (10 * value.absolute().hi + alpha * slope))
    y = up(gain.hi * alpha**5 * (10 * value.absolute().hi + slope))
    u, v, w = variation(tr, m, lam, tube, trials[0], Q(o["linear_sq"]))
    first = up(t * min(t / 2, 1 / Q(m["omega"][0])))
    out = close(first, t * t / 2, u, v, w, x, y)
    if out["status"] == "bounded":
        X, Y = map(Q, out["fields"])
        out["signal_max"] = str(up(P.hi * X + tube * Y))
    return {
        "ids": ids,
        "days": str(t),
        "scale": lam.record(),
        "radius": P.record(),
        "tube": str(tube),
        "rate": relative(gain).record(),
        "alpha": str(up(alpha)),
        "law": law,
        "initial": acc,
        "sign": sign,
    } | out
