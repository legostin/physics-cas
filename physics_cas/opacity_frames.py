"""Weighted trace bounds for a charged spectrum seen by the photon."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from .casimir_shells import check, lower, shells, upper
from .evolve_model import root
from .sumrule_shells import joint, types

UNIT = 10**16


@dataclass(frozen=True)
class Frame:
    degree: int
    slope: Q
    sizes: tuple
    weights: tuple
    norm: Q
    moment: Q
    loss: Q
    overlap: Q
    delta: tuple
    multiplicity: Q

    def record(self):
        return {
            "degree": self.degree,
            "slope": str(self.slope),
            "sizes": list(self.sizes),
            "weights": list(map(str, self.weights)),
            "norm": str(self.norm),
            "moment": str(self.moment),
            "loss": str(self.loss),
            "overlap": str(self.overlap),
            "delta": list(self.delta),
            "multiplicity": str(self.multiplicity),
        }


@lru_cache(maxsize=12)
def products(d, cut):
    """The two-column correlation is quadratic in the taper.

    Precompute its coefficients even for paired sets too large to enumerate.
    j and l are the two squared lengths. For a cut k,
    the shell of squared length i has weight 1+slope*(k-i).
    """
    out = [[] for _ in range(cut + 1)]
    for p in types(d, 4 * cut):
        b = sum(x * x for x in p)
        if not b:
            continue
        rows = [[0, 0, 0] for _ in range(cut + 1)]
        for j, l, n in joint(p, cut):
            if not j or not l:
                continue
            item = rows[max(j, l)]
            item[0] += n
            item[1] += (j + l) * n
            item[2] += j * l * n
        u = v = w = 0
        for k in range(1, cut + 1):
            r = rows[k]
            u += r[0]
            v += r[1]
            w += r[2]
            if u:
                out[k].append((b, p, u, 2 * k * u - v, k * k * u - k * v + w))
    return tuple(tuple(row) for row in out)


@lru_cache(maxsize=20)
def frames(d, cut, probe, strategy):
    """Diagonal and off-diagonal bounds using 4 k Mmax² ≤ E²."""
    sizes = shells(d, cut)
    data = products(d, cut)
    slopes = (Q(0),)
    if strategy == "weighted":
        slopes += tuple(map(Q, ("1/32", "1/16", "1/8", "1/4", "1/2", "1", "2", "4", "8")))
    out = []
    for k in range(1, cut + 1):
        if not sizes[k]:
            continue
        factor = 1 / (4 * k * probe**2)
        for slope in slopes:
            h = sizes[1 : k + 1]
            a = tuple(1 + slope * (k - j) for j in range(1, k + 1))
            N = sum(i * j for i, j in zip(h, a, strict=True))
            B = sum(j * w * h[j - 1] for j, w in enumerate(a, 1))
            H = max(w * (1 + j * factor) for j, w in enumerate(a, 1))

            def pairs(k=k, slope=slope, factor=factor):
                for b, p, u, v, w in data[k]:
                    c = u + v * slope + w * slope**2
                    yield (1 + b * factor) * c, p, c

            C, p, m = max(pairs())
            out.append(Frame(k, slope, h, a, N, B, H, C, p, m))
    return tuple(out)


def threshold(frame, target, noise):
    """Minimize t T + sqrt(T (noise + sum (a-t)_+²)), t ≥ 0.

    Use an analytic stationary point on each piece and evaluate a rational
    trial value. The certificate uses only the value, not optimality.
    """
    n = a = b = 0
    for i, (size, w) in enumerate(zip(frame.sizes, frame.weights, strict=True)):
        n += size
        a += size * w
        b += size * w * w
        if n <= target:
            continue
        low = frame.weights[i + 1] if i + 1 < len(frame.weights) else Q(0)
        q = target * (noise + b - a * a / n) / (n * (n - target))
        t = lower(a / n - root(q).hi, UNIT)
        if t >= low:
            return min(w, t)
    return Q(0)


@dataclass(frozen=True)
class Trace:
    frame: Frame
    center: Q
    diagonal: Q
    maximum: Q
    active: Q
    gap: Q

    def record(self):
        return self.frame.record() | {
            "center": str(self.center),
            "diagonal": str(self.diagonal),
            "max_trace": str(self.maximum),
            "active": str(self.active),
            "gap": str(self.gap),
        }


@lru_cache(maxsize=120)
def candidates(d, cut, probe, strategy, D, T):
    output = []
    for f in frames(d, cut, probe, strategy):
        A = f.norm - f.loss * D
        if A <= T:
            continue
        noise = f.overlap * D
        t = max(f.weights) if strategy == "plain" else threshold(f, T, noise)
        Z = sum(n * max(0, w - t) ** 2 for n, w in zip(f.sizes, f.weights, strict=True))
        bound = upper(t * T + root(T * (noise + Z)).hi, UNIT)
        check(bound >= t * T and (bound - t * T) ** 2 >= T * (noise + Z))
        if A > bound:
            output.append(Trace(f, t, Z, bound, A, A - bound))
    return tuple(output)
