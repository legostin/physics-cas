"""Finite-amplitude alternative for two independent modes of the same degree."""

from fractions import Fraction as Q

from .casimir_shells import lower, upper
from .evolve_model import root
from .exposure_regimes import choose, nth
from .virial import triples


def eigen(modes, side):
    a = b = c = Q(0)
    for t in modes:
        u, v = t["wave"]
        w = Q(t["value"][side])
        a += u * u * w
        b += u * v * w
        c += v * v * w
    radius = root((a - c) ** 2 + 4 * b**2).hi
    return (a + c + (2 * side - 1) * radius) / 2


def pair_bounds(data, hi):
    modes = data["modes"]
    rest = data["rest"]
    least = min(Q(t["value"][0]) for t in modes)
    if least <= 0:
        return None
    x = lower(eigen(modes, 0))
    y = upper(eigen(modes, 1))
    loss = upper(4 * hi * Q(rest["loss"]))
    neg = upper(hi * Q(rest["lx"]))
    stiffness = lower(Q(2, 5) * x - neg)
    threshold = lower(Q(99, 100) * (4 * least - loss))
    if min(threshold, stiffness) <= 0:
        return None
    force = Q(0)
    aligned = Q(0)
    for t in modes:
        a, b = t["wave"]
        if abs(a) == abs(b):
            aligned += Q(abs(a), 4)
        force += root(Q(a * a + b * b)).hi * Q(t["value"][1])
    return {
        "min_eigen": x,
        "max_eigen": y,
        "loss": loss,
        "neg": neg,
        "stiffness": stiffness,
        "threshold": threshold,
        "force": upper(force),
        "aligned": aligned if all(abs(t["wave"][0]) == abs(t["wave"][1]) for t in modes) else 0,
        "first": upper(hi * Q(rest["fx"])),
        "second": upper(hi * Q(rest["xx"])),
    }


def compare(c, t, d):
    # Write T=K S lambda^d. Below the split E>=T*threshold bound
    # acceleration by an absolute Fourier sum. Above it the origin well
    # is trapped by both phase barriers and has bounded eccentricity.
    b = c["threshold"]
    small = min(t.scale.hi, nth(t.energy / (b * t.signal * t.height), d).hi)
    e = t.energy * (1 + c["loss"] / b)
    rate = e + t.energy * c["force"] / b
    if c["aligned"]:
        # A trapped axis contributes at most twice its potential, an
        # untrapped axis at most |k|/4 times the available energy.
        rate = min(rate, e * (1 + c["aligned"]))
    f = t.background[0] * t.weight * small ** (t.order - d)
    low = upper(rate + (c["first"] + f) * t.energy / b)
    gap = max(w for _, _, _, w, _ in triples(t.rows))
    k = c["stiffness"]
    large = min(t.scale.hi, nth(t.energy / (gap * k * t.height), d - 2).hi)
    extra = t.background[1] * t.weight * large ** (t.order - d)
    slope = root(c["max_eigen"] * (1 + c["neg"] / k) / k).hi
    high = upper(t.energy * max(Q(1), slope + (c["second"] + extra) / k))

    def part(limit, rate):
        w = choose(t.rows, Q(0), rate, (Q(0), Q(0)) if t.uniform else None)
        status = "excluded" if Q(w["margin"]) > 0 else "open"
        if limit < t.scale.lo:
            status = "scale"
        return {"upper_scale": str(limit), "rate": str(rate), "witness": w, "status": status}

    first = part(small, low)
    second = part(large, high)
    return {
        "low": first,
        "high": second,
        "gap": str(gap),
        "status": "open" if "open" in (first["status"], second["status"]) else "excluded",
        "bounds": {k: str(v) for k, v in c.items()},
    }
