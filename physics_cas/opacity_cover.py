"""Continuous scale cover by positive combinations of x² and x^(-n)."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache, lru_cache
from math import floor

from .casimir_shells import check, lower, upper
from .evolve_model import root
from .exposure_regimes import nth
from .mixing_cover import TAU_HI
from .opacity_frames import UNIT, Trace, candidates

SCALE = 10**14
GRID = 10**6


def strict(q):
    return Q(floor(root(q).hi * GRID) + 1, GRID)


@dataclass(frozen=True)
class Envelope:
    n: int
    constant: Q
    start: Q
    stop: Q
    cap: Q

    def point(self, x):
        check(0 < x <= self.stop)
        y = self.cap if x <= self.start else self.cap * (self.start / x) ** self.n
        return x, upper(y, UNIT)

    def record(self):
        return {k: str(getattr(self, k)) for k in ("constant", "start", "stop", "cap")}


def envelope(n, G, M, m, minimum, floor_ratio):
    """x = M / Dbar, y = (m / Dbar)^2, y x^n ≤ mmax² / constant."""
    # The volume suppression exp(-count λ²) can only increase Dbar.
    h = Q("6.62607015e-34")
    joule = Q("1.602176634e-19")
    A = lower(h * 299792458**5 / (4 * G * joule**2 * TAU_HI ** (n + 2)))
    check(A > 0)
    c = m**2 / A
    right = upper(nth(M**2 / A, n + 2).hi, SCALE)
    turn = upper(max(nth(c * minimum**2, n).hi, nth(c * floor_ratio**2, n + 2).hi), SCALE)
    x = min(turn, right)
    cap = 1 / minimum**2
    if floor_ratio:
        cap = min(cap, (x / floor_ratio) ** 2)
    cap = upper(cap, UNIT)
    check(A * right ** (n + 2) >= M**2 and (x == right or cap * x**n >= c))
    return Envelope(n, A, x, right, cap)


@dataclass(frozen=True)
class Bound:
    trace: Trace
    reach: Q
    mass: Q
    kinetic: Q
    support: Q

    def at(self, x, y):
        return max(self.mass * y + self.kinetic * x * x, self.support * x * x)

    def record(self):
        return self.trace.record() | {"reach": str(self.reach)}


@lru_cache(maxsize=100)
def table(d, cut, strategy, probe, stiffness, D, T, r, reach):
    # Faster comparisons using rounded-up coefficients. The final certificate
    # always checks the corresponding inequality in unrounded arithmetic.
    records = []
    for h in reach:
        for item in candidates(d, cut, probe * h, strategy, D, T):
            f = item.frame
            mass = upper(4 * item.active / item.gap, UNIT)
            kinetic = upper(4 * stiffness * r * f.moment / item.gap, UNIT)
            support = upper(4 * f.degree * r * h * h, UNIT)
            records.append(Bound(item, h, mass, kinetic, support))
    # Remove bounds dominated for every pair (x²,y) of nonnegative numbers.
    result = []
    for p in sorted(records, key=lambda v: (v.mass, v.kinetic, v.support)):
        if all(q.support > p.support or q.kinetic > p.kinetic for q in result):
            result.append(p)
    return len(records), tuple(result)


def cover(e, items, depth):
    if not items:
        return {"fraction": None, "single": None, "pieces": []}

    @cache
    def values(a):
        point = e.point(a)
        return tuple(s.at(*point) for s in items)

    def best(a, b):
        return min(
            (max(l, r), i) for i, (l, r) in enumerate(zip(values(a), values(b), strict=True))
        )

    left, right = e.start, e.stop
    single = strict(best(left, right)[0])
    baseline = strict(max(min(values(left)), min(values(right))))

    def step(a, b, l):
        value, i = best(a, b)
        if not l or a == b or value < baseline**2:
            return [(a, b, value, i)]
        m = (a + b) / 2
        subs = step(a, m, l - 1) + step(m, b, l - 1)
        if strict(max(row[2] for row in subs)) >= strict(value):
            return [(a, b, value, i)]
        return subs

    rows = step(left, right, depth)
    fraction = strict(max(t[2] for t in rows))
    check(baseline <= fraction <= single)
    parts = []
    for a, b, value, i in rows:
        ends = [list(map(str, e.point(t))) for t in (a, b)]
        check(value < fraction**2)
        parts.append({"endpoints": ends, "trial": i})
    chosen = sorted({p["trial"] for p in parts})
    return {
        "fraction": str(fraction),
        "single": str(single),
        "endpoint_search": str(baseline),
        "pieces": parts,
        "witnesses": {str(i): items[i].record() for i in chosen},
    }
