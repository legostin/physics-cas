"""Overlap counts for symmetric sets of internal momentum shifts."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from .casimir_shells import shells


def types(d, limit, stop=None):
    """One decreasing nonnegative representative per signed permutation orbit."""
    if not d:
        yield ()
        return
    m = isqrt(limit)
    for x in range(min(m, stop if stop is not None else m) + 1):
        for tail in types(d - 1, limit - x * x, x):
            yield (x,) + tail


@lru_cache(maxsize=4096)
def joint(delta, cut):
    """Count pairs q, q + delta by both squared lengths."""
    if not delta:
        return ((0, 0, 1),)
    v = delta[-1]
    edges = isqrt(cut)
    a = defaultdict(int)
    for s, t, n in joint(delta[:-1], cut):
        for x in range(-edges, edges - v + 1):
            i = s + x * x
            j = t + (x + v) ** 2
            if i <= cut and j <= cut:
                a[i, j] += n
    return tuple((s, t, n) for (s, t), n in sorted(a.items()))


@lru_cache(maxsize=32)
def multiplicities(d, cut):
    # Only the maximum intersection for a fixed displacement length
    # enters the bound. Neither zero column is retained.
    by = [{} for _ in range(cut + 1)]
    for delta in types(d, 4 * cut):
        b = sum(v * v for v in delta)
        if not b:
            continue
        new = [0] * (cut + 1)
        for i, j, n in joint(delta, cut):
            if min(i, j) > 0:
                new[max(i, j)] += n
        value = 0
        for k, n in enumerate(new):
            value += n
            if value > by[k].get(b, (0, None))[0]:
                by[k][b] = (value, delta)
    return tuple(tuple((b, n, v) for b, (n, v) in sorted(row.items())) for row in by)


@dataclass(frozen=True)
class Frame:
    degree: int
    count: int
    squares: int
    cost: Q
    loss: Q
    overlap: Q
    delta: tuple
    repetitions: int

    def record(self):
        return {
            "degree": self.degree,
            "count": self.count,
            "squares": self.squares,
            "cost": str(self.cost),
            "loss": str(self.loss),
            "overlap": str(self.overlap),
            "delta": list(self.delta),
            "repetitions": self.repetitions,
        }


def frames(d, cut, r, stiffness):
    sizes = shells(d, cut)
    counts = multiplicities(d, cut)
    n = s = 0
    for k in range(1, cut + 1):
        if not sizes[k]:
            continue
        n += sizes[k]
        s += sizes[k] * k
        c, p, m = max(((1 + r * b) * a, v, a) for b, a, v in counts[k])
        yield Frame(k, n, s, stiffness * r * s, 1 + r * k, c, p, m)
