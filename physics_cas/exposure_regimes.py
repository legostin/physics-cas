"""Certified fast and slow contributions to three clock averages."""

from dataclasses import dataclass
from fractions import Fraction as Q

from sympy import integer_nthroot

from .casimir_shells import PI, check, lower, upper
from .evolve_model import root
from .vacuum_series import Box
from .virial import interpolate, triples


def nth(q, k):
    grid = 10**36
    z = q.numerator * grid**k // q.denominator
    a = int(integer_nthroot(z, k)[0])
    b = a if (a**k) * q.denominator == q.numerator * grid**k else a + 1
    return Box(Q(a, grid), Q(b, grid))


def choose(table, amplitude, rate, boundary=None):
    """Compare a bounded remainder plus a twice differentiable slow signal.

    For arbitrary positive unit exposure, use one unknown evaluation time
    per window. For the uniform kernel the barycentre is known.
    """
    best = None
    for keys, lo, hi, gap, span in triples(table):
        a, b, c = [table[z] for z in keys]
        if boundary is not None:
            lo = hi = (b.t - a.t) / (c.t - a.t)
            gap = b.side * (b.y - interpolate(a.y, c.y, lo))
            span = (b.t - a.t) * (c.t - b.t)

        def cap(row):
            if boundary is None or not row.width:
                return amplitude
            u, v = boundary
            return min(amplitude, u / row.width + v)

        margins = []
        for weight in (lo, hi):
            # For a free exposure apply the integral mean-value theorem
            # to the FULL signal including its affine part, once per row.
            width = Q(0)
            if boundary is not None:
                width = (b.width**2 + interpolate(a.width**2, c.width**2, weight)) / 3
            slow = rate * (span + width) / 2
            fast = cap(b) + interpolate(cap(a), cap(c), weight)
            margins.append((upper(fast + slow), upper(fast), upper(slow), weight))
        tail, fast, slow, t = max(margins)
        margin = lower(gap - tail)
        if best is None or margin > best[0]:
            best = (
                margin,
                {
                    "indices": list(keys),
                    "fraction": str(t),
                    "gap": str(gap),
                    "upper": str(tail),
                    "fast": str(fast),
                    "slow": str(slow),
                    "margin": str(margin),
                },
            )
    check(best is not None)
    return best[1]


@dataclass(frozen=True)
class Clock:
    rows: tuple
    slope: Q
    scale: Box
    energy: Q
    signal: Q
    height: Q
    weight: Q
    order: int
    background: tuple
    uniform: bool


def correction(t, k, lam):
    return upper(t.background[k - 1] * t.weight * lam ** (t.order - 5))


def partition(c, t, d):
    """The split is by soft potential height, not a grid of guessed masses."""
    x = c["kx"] * c["mx"] ** 2 / (c["q"] * t.scale.hi ** (5 - d))
    y = c["ky"] * (c["my"] / c["vmax"]) ** 2
    b = lower(min(x, y) * Q(99, 100))
    if not b:
        return None
    lam = nth(t.energy / (b * t.height * t.signal), 5)
    if not lam.lo:
        return None
    return {
        "hard": str(lower(x)),
        "soft": str(lower(y)),
        "threshold": str(b),
        "cross": lam.record(),
    }


def low(c, t, d, tilt, partition):
    hi = min(t.scale.hi, Q(partition["cross"][1]))
    b = Q(partition["threshold"])
    e = upper(t.energy * (1 + 4 * hi * c["loss"] / b))
    S = t.signal
    # A necessary slope after removing the unknown linear drift.
    lo = max(t.scale.lo, root(t.slope**2 / (S * e)).lo)
    out = {"scale": [str(lo), str(hi)], "speed_sq": str(e), "slope": str(t.slope)}
    if lo > hi:
        return out | {"status": "slope"}
    J = t.height * S * lo**d
    if not J or 4 * J * c["a"] <= e * c["q"]:
        return out | {"status": "open", "by": "barrier"}
    # First bound |angle| by the chord inequality, then refine it by Taylor.
    square = upper(PI.hi**2 * e * c["q"] / (4 * J * c["a"]))
    mu = lower(1 - square / 12)
    check(mu > 0)
    amp = root(S * e * hi ** (4 - d) / (mu * c["a"] * t.height)).hi
    extra = correction(t, 1, hi)
    rate = upper(e + t.energy * (c["fy"] + extra) / b) if tilt else Q(0)
    boundary = None
    if t.uniform:
        # Integration by parts against P sinc(x) sin(y). This identity
        # is specific to a hard axis aligned with the readout coordinates.
        if not tilt:
            u = upper(root(S * e).hi * lo ** (3 - d) / (t.height * c["a"]))
            drive = S * hi ** (7 - d) * (c["fx"] + extra)
            v = upper(
                (Q(3, 2) * e / (t.height * lo ** (d - 2)) + drive) / c["a"] + amp * square / 6
            )
            boundary = u, v
            out["boundary"] = [str(u), str(v)]
        else:
            boundary = Q(0), amp
    witness = choose(t.rows, amp, rate, boundary)
    return out | {
        "status": "excluded" if Q(witness["margin"]) > 0 else "open",
        "barrier": str(lower(4 * J * c["a"] / c["q"])),
        "angle_sq": str(square),
        "mu": str(mu),
        "amplitude": str(amp),
        "rate": str(rate),
        "witness": witness,
    }


def high(c, t, d, tilt, partition):
    # K>=K0 and K*lambda^5>=K0*cross^5 bound K*lambda^p below
    # at cross, for every p between 0 and 5.
    lam = max(t.scale.lo, Q(partition["cross"][0]))
    x = upper(t.energy / (t.height * lam ** (d - 2) * c["kx"]))
    y = upper(t.energy / (t.height * lam**3 * c["ky"]))
    amp = upper((root(x * y).hi + (x if tilt else 0)) / 2)
    rate = Q(0)
    direct = {}
    if tilt:
        # Any fit must attain at least half a measured contrast. The
        # quadratic well bounds |z| by half the squared field norm.
        gap = max(v for _, _, _, v, _ in triples(t.rows))
        ky = min(c["ky"], c["kx"] / t.scale.hi ** (5 - d))
        cube = min(t.scale.hi**3, t.energy / (gap * ky * t.height))
        direct = {"gap": str(gap), "stiffness": str(lower(ky)), "cube": str(upper(cube))}
        extra = upper(t.background[1] * t.weight * cube * t.scale.hi ** (t.order - 8))
        xy = root(t.scale.hi ** (5 - d) / (c["kx"] * c["ky"])).hi / 2
        rate = upper(t.energy * (1 + (c["yy"] + extra) / c["ky"] + (c["xy"] + extra) * xy))
    witness = choose(t.rows, amp, rate, (Q(0), amp) if t.uniform else None)
    return direct | {
        "status": "excluded" if Q(witness["margin"]) > 0 else "open",
        "lower": str(lam),
        "hard_sq": str(x),
        "soft_sq": str(y),
        "amplitude": str(amp),
        "rate": str(rate),
        "witness": witness,
    }


def assess(c, t, d, axis):
    p = partition(c, t, d)
    if not p:
        return {"status": "open", "by": "split"}
    tilt = all(axis)
    lo, hi = low(c, t, d, tilt, p), high(c, t, d, tilt, p)
    passed = lo["status"] != "open" and hi["status"] != "open"
    return {
        "status": "excluded" if passed else "open",
        "partition": p,
        "low": lo,
        "high": hi,
        "bounds": {k: str(v) for k, v in c.items()},
    }
