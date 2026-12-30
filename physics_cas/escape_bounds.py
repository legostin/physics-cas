"""Outward Epstein intervals for a fixed exponent and every collapsing face."""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil

from .casimir_shells import PI, check, norm, prefactor, relative, shells
from .evolve_model import root
from .vacuum_series import Box


def envelope(d, p, cut):
    """Integrate the Gaussian ball count from sqrt(cut), at power p>d."""
    base = 2 * PI.hi * Q("2.718282") / d
    # Square the unknown tail to avoid a dimension parity branch.
    square = base**d * Q("1.000001") ** (2 * d) * Q(p, p - d) ** 2 / cut ** (p - d)
    return root(square, 58).hi


@lru_cache(maxsize=512)
def face(d, p, cut):
    m = shells(d, cut)
    q = norm(p - 4, cut)
    # Round only after summing all shells. A fixed grid keeps the rational sizes small.
    lo = hi = 0
    grid = 10**44
    for a, c in zip(q, m, strict=True):
        if c:
            lo += (a.lo * c * grid) // 1
            hi += ceil(a.hi * c * grid)
    rest = envelope(d, p, cut)
    raw = Box(Q(lo, grid), Q(hi, grid))
    value = relative(Box(raw.lo / d, (raw.hi + rest) / d))
    check(2 <= value.lo <= value.hi)
    return raw, rest, value


def check_setup(n, p, cut):
    check(type(n) is int and 2 <= n <= 64 and type(p) is int and n < p <= n + 64)
    check(type(cut) is int and max(n, 16) <= cut <= 512)


def threshold(n, p, cut, price, rate):
    check_setup(n, p, cut)
    check(price >= 0 and rate > 0)
    rows = []
    for d in range(1, n + 1):
        raw, rest, c = face(d, p, cut)
        rows.append({"d": d, "head": raw.record(), "tail": str(rest), "per_axis": c.record()})
    a = face(n - 1, p, cut)[2]
    c = face(n, p, cut)[2]
    coefficient = relative((c - a).scale(n))
    reply = {
        "n": n,
        "power": p,
        "rate": str(rate),
        "price": str(price),
        "faces": rows,
        "critical": a.record(),
        "cube": c.scale(n).record(),
        "constant": coefficient.record(),
        "cut": cut,
    }
    if p == n + 4:
        factor = prefactor(n)
        reply |= {"prefactor": factor.record(), "physical": relative(factor * a).record()}
    if price == 0 or rate < p:
        witness = 1
        status = "escape"
    elif rate > p:
        witness = None
        status = "confined"
    elif price >= a.hi:
        witness = None
        status = "minimum"
    else:
        witness = next((d for d in range(1, n) if face(d, p, cut)[2].lo > price), None)
        status = "escape" if witness else "open"
    if witness is not None:
        k = witness
        reply["ray"] = {
            "shrinking": k,
            "direction": ["-1"] * k + [str(Q(k, n - k))] * (n - k),
            "negative_lower": str(k * face(k, p, cut)[2].lo),
            "positive": str(price * k if rate == p else 0),
        }
    return reply | {"status": status}
