"""Flux-normalized two-port scattering and exact power envelopes on a delay circle."""

from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from .drive_models import check
from .enclose_family import Band
from .rational_box import Ratio
from .scatter_inverse import stack, strings

CHANNELS = ("left", "right", "through", "loss", "real")


@lru_cache(maxsize=512)
def cosines(x, n):
    out = [Q(1), x]
    for _ in range(2, n + 1):
        out.append(2 * x * out[-1] - out[-2])
    return out[: n + 1]


def correlate(a, b, x):
    """Re(A(s exp(i θ)) conj(B(s exp(i θ)))) in ascending powers of s."""
    cos = cosines(x, max(len(a), len(b)) - 1)
    values = [Q(0)] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            values[i + j] += c * d * cos[abs(i - j)]
    return tuple(values)


def polynomial(a, s):
    return sum(v * s**i for i, v in enumerate(a))


@lru_cache(maxsize=512)
def transfer(r):
    n, d = stack(r)
    other, e = stack(tuple(-v for v in reversed(r)))
    check(e == d and other == tuple(-v for v in reversed(n)))
    return n, d, other, prod(1 - v * v for v in r)


def surface(r, channel, x):
    n, d, rev, k = transfer(r)
    den = correlate(d, d, x)
    if channel == "left":
        y = correlate(n, n, x)
    elif channel == "right":
        y = correlate(rev, rev, x)
    elif channel == "through":
        y = tuple(k if i == len(r) - 1 else Q(0) for i in range(len(den)))
    elif channel == "loss":
        y = [v - w for v, w in zip(den, correlate(n, n, x), strict=True)]
        y[len(r) - 1] -= k
    else:
        check(channel == "real")
        y = correlate(n, d, x)
    return Ratio(
        tuple(((i,), a, b) for i, (a, b) in enumerate(zip(y, den, strict=True))), (len(den) - 1,)
    )


def balance(r, x, s):
    """Local losses include both passes. This is independent of 1−R−T."""
    ref = r[-1] ** 2
    through = 1 - ref
    absorbed = []
    previous = Q(1)
    for j in range(len(r) - 2, -1, -1):
        n, d = stack(r[j:])
        den = polynomial(correlate(d, d, x), s)
        coupling = (1 - r[j] ** 2) * previous / den
        absorbed = [coupling * (1 - s) * (1 + s * ref), *(coupling * s * t for t in absorbed)]
        through *= coupling * s
        ref = polynomial(correlate(n, n, x), s) / den
        check(ref + through + sum(absorbed) == 1 and min(ref, through, *absorbed) >= 0)
        previous = den
    check(
        ref == surface(r, "left", x).value((s,)) and through == surface(r, "through", x).value((s,))
    )
    return {"reflected": str(ref), "transmitted": str(through), "absorbed": strings(absorbed)}


def envelope(r, point):
    channel, x, s, error, _ = point
    f = surface(r, channel, x)
    outer = f.bounds((s,))
    # Positive denominator controls certify a regular interval. A poor bound
    # discards the probe for this model rather than narrowing its predictions.
    if outer is None:
        return None
    values = [f.value((v,)) for v in (s.lo, s.mid, s.hi)]
    check(all(outer.contains(v) for v in values))
    pad = Band(-error, error)
    inner = Band(min(values), max(values))
    return {
        "nominal": str(values[1]),
        "range": outer.show(),
        "inner": (inner + pad).show(),
        "outer": (outer + pad).show(),
    }
