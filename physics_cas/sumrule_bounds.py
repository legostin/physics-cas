"""Analytic profile-independent inequalities on finite timelike intervals."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

from .casimir_shells import check, lower, upper
from .evolve_model import root

UNIT = 10**20


@dataclass(frozen=True)
class Band:
    degree: int
    lo: Q
    hi: Q
    zero: Q
    first: Q
    income: Q
    cost: Q
    covariance: Q

    def record(self):
        return {
            "degree": self.degree,
            "inverse_s": [str(self.lo), str(self.hi)],
            "moments": [str(self.zero), str(self.first)],
            "strength": str(self.income),
            "elastic": str(self.cost),
            "variance": str(self.covariance),
        }


def moment(a, b):
    x = b - a
    y = (b * b - a * a) / 2
    z = (b**3 - a**3) / 3
    return x - y, y - z


@lru_cache(maxsize=4096)
def segment(f, a, b):
    j, k = moment(a, b)
    v = j - 4 * k
    check(v > 0)
    return Band(f.degree, a, b, j, k, v * f.count - 4 * k * f.cost, v * f.loss, j * f.overlap)


def change(a, b):
    """Crossing of unpenalized response lines in inverse squared energy."""
    n = a.count - (b.count if b else 0)
    x = a.cost - (b.cost if b else 0)
    return Q(n, 4) / (n + x)


def bands(selected, start):
    # With increasing radius the mean additional kinetic cost increases.
    # Switch frames where their linear strengths intersect. Round inwards
    # so that no spectral weight is ever spent twice.
    last = None
    for i, f in enumerate(selected):
        b = lower(change(f, last), UNIT)
        if b <= start:
            break
        a = start
        if i + 1 < len(selected):
            a = max(start, upper(change(selected[i + 1], f), UNIT))
        if a < b:
            yield segment(f, a, b)
        last = f


def dual(items, loop, F):
    """Choose a common Young coefficient to absorb the unknown form factors."""
    x, y, w = (F * sum(getattr(t, k) for t in items) for k in ("income", "cost", "covariance"))
    if x <= 0 or w <= 0:
        return Q(0), Q(0)
    t = upper((y - loop + root((y - loop) ** 2 + loop * w).hi) / (2 * loop), UNIT)
    check(t > 0 and 4 * t * ((1 + t) * loop - y) >= w)
    return lower(x / (1 + t)), t


def search(frames, start, loop, F, policy):
    tested = 0
    best = Q(0), Q(0), ()
    for m in range(1, (len(frames) if policy == "combine" else min(1, len(frames))) + 1):
        for selected in combinations(frames, m):
            tested += 1
            items = tuple(bands(selected, start))
            value, t = dual(items, loop, F)
            if value > best[0]:
                best = value, t, items
    value, t, items = best
    return {
        "lower": str(value),
        "young": str(t),
        "tested": tested,
        "bands": [v.record() for v in items],
    }


def count(f, start, D):
    """Integer lower bound on the number of new states below half the edge."""
    if 4 * start >= 1:
        return 0
    x = (1 - 4 * start) * (f.count - f.loss * D) - 4 * start * f.cost
    c = f.overlap * D

    def enough(n):
        return n >= x or (x - n) ** 2 <= n * c

    a, b = -1, f.count
    while b - a > 1:
        m = (a + b) // 2
        if enough(m):
            b = m
        else:
            a = m
    return b


def multiplicity(frames, start, bounds):
    output = []
    for D in bounds:
        m, k = max(((count(f, start, D), f.degree) for f in frames), default=(0, 0))
        output.append({"direct_max": str(D), "partners": m, "degree": k if m else None})
    return output


def isolated(frames, start):
    """If there is no additional charged state below the edge, D must pay."""
    best = Q(0), None
    for f in frames:
        h = 1 - 4 * start
        if h <= 0:
            continue
        x = lower((h * f.count - 4 * start * f.cost) / (f.loss * h))
        if x > best[0]:
            best = x, f.degree
    return {"direct_min": str(best[0]), "degree": best[1]}
