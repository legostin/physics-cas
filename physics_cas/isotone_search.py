"""Numerical proposal of small witnesses in the twist-four model.

The scan ranks candidate sectors only. Rational certification uses fresh
field enclosures and no floating comparison from this module.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, prod

from . import flux_bounds as fb
from . import matching_search as ms
from .casimir_shells import check


@dataclass(frozen=True)
class Point:
    x: int
    g: int
    energy: float
    ratio: float
    scale: float

    @property
    def key(self):
        return self.x, self.g


def retune(p, volume):
    """Secant method for a prescribed volume at fixed x."""
    f = volume / p.volume - 1
    if abs(f) < 1e-9:
        return p
    z = p.G + max(-24.0, min(24.0, 1320 * f))
    for _ in range(16):
        q, _ = ms.stationary(p.x, z, p.y)
        g = volume / q.volume - 1
        if abs(g) < 1e-9:
            return q
        check(abs(g - f) > 1e-13, "Вырожденный шаг по потоку")
        step = -g * (z - p.G) / (g - f)
        p, f, z = q, g, z + max(-35.0, min(35.0, step))
    raise ValueError("Не найдена точка с заданной связью")


@lru_cache(maxsize=1)
def grid():
    ref = ms.ref_center()
    vol, mass = float(prod(ref[:6])), float(prod(ref[:7]))
    rows = []
    for sign in (1, -1):
        for p in ms.samples(sign, 0):
            q = retune(p, vol)
            x = p.x
            k = 2 * x - 4
            z = 8 * round((q.G - k) / 8) + k
            for shift in (-1, 1):
                seed = q.y
                for h in range(-8, -49, -8) if shift < 0 else range(0, 49, 8):
                    r, e = ms.stationary(x, z + h, seed)
                    ratio = vol / r.volume
                    rows.append(Point(x, z + h, e, ratio, prod(r.lengths) / mass))
                    seed = r.y
                    if abs(ratio - 1) > 0.017:
                        break
    return tuple(rows)


def coverage(rows):
    patterns = set()
    for a, b in combinations(sorted(rows, key=lambda p: p.energy), 2):
        if b.energy - a.energy < 1 or abs(a.scale - b.scale) < 0.0002 or a.ratio == b.ratio:
            continue
        patterns.add((b.ratio > a.ratio, b.scale > a.scale))
    return len(patterns) == 4


def tight(rows):
    """Smallest scanned span of g^2/g0^2 among resolved quadruples."""
    data = sorted(rows, key=lambda p: p.ratio)
    best = None
    width = float("inf")
    for i, a in enumerate(data[:-3]):
        for j in range(i + 3, len(data)):
            b = data[j]
            if b.ratio - a.ratio >= width:
                break
            for c, d in combinations(data[i + 1 : j], 2):
                if coverage((a, b, c, d)):
                    best = (a, b, c, d)
                    width = b.ratio - a.ratio
                    break
    return best


def robust(rows):
    """Take the union of the strongest individual obstructions."""
    selected = set()
    for s, t in product((1, -1), repeat=2):

        def price(p, s=s, t=t):
            a, b = p
            return min(
                s * (b.energy - a.energy) / (a.energy + b.energy),
                t * (b.ratio - a.ratio) / (a.ratio + b.ratio),
                (a.scale - b.scale) / (a.scale + b.scale),
            )

        pair = max(permutations(rows, 2), key=price, default=None)
        if pair is None or price(pair) <= 0:
            return None
        selected.update(pair)
    return selected


def within(ppm, positive):
    return [
        p
        for p in grid()
        if 0 < p.energy < 100 and abs(p.ratio - 1) * 10**6 < ppm and (not positive or p.x > 0)
    ]


@lru_cache(maxsize=32)
def select(ppm, positive, strategy):
    points = within(ppm, positive)
    chosen = (tight if strategy == "tight" else robust)(points)
    check(chosen, "Численный проход не нашёл набора для всех направлений")
    return tuple(v.key for v in sorted(chosen, key=lambda p: (p.energy, p.x, p.g)))


@lru_cache(maxsize=128)
def center(x, z):
    p = ms.samples(1 if x > 0 else -1, 0)[(abs(x) - 1) // 2]
    n = max(1, ceil(abs(p.G - z) / 20))
    check(n <= 50, "Сектор далеко от опорного уровня")
    seed = p.y
    for step in range(1, n + 1):
        g = z if step == n else p.G + (z - p.G) * step / n
        s, _ = ms.stationary(x, g, seed)
        seed = s.y
    c = ms.snap((*s.lengths, *s.shears), (3, 5, 7, 7, 6, 7, 7, 14, 14, 13))
    return fb.refine((x, 1, z), c)
