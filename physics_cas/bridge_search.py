"""Exact cross-domain model selection. Only training rows enter this module."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import groupby
from math import prod

from .bridge_models import Map, check, maps, signed, structures


@dataclass(frozen=True)
class Fit:
    mapping: Map
    low: Q
    high: Q
    left: str
    right: str


def bounds(row, k, z):
    """Unexpanded positive coefficient interval or no information at zero."""
    if z is None:
        return "pole"
    low, high = row.y
    if not low and not z:
        return None
    if low * z <= 0:
        return "sign"
    a, b = signed(low, k) / z, signed(high, k) / z
    return min(a, b), max(a, b)


def local(domain, k, a, mapping):
    low = high = None
    for row in domain.train:
        value = mapping.evaluate(row.values)
        interval = bounds(row, k, None if value is None else value * row.kernel(a))
        if isinstance(interval, str):
            return interval
        if interval is None:
            continue
        l, h = interval
        if low is None or l > low:
            low, left = l, row.name
        if high is None or h < high:
            high, right = h, row.name
    return Fit(mapping, low, high, left, right)


def error(l, h):
    return max(Q(0), (l - h) / (l + h))


@dataclass(frozen=True)
class Law:
    k: int
    a: int
    dimension: tuple
    coefficient: tuple
    fits: tuple

    @property
    def low(self):
        return max(v.low for v in self.fits)

    @property
    def high(self):
        return min(v.high for v in self.fits)

    @property
    def loss(self):
        return error(self.low, self.high)

    @property
    def cost(self):
        return self.k + abs(self.a) + sum(v.mapping.cost for v in self.fits)

    def interval(self, e):
        return self.low * (1 - e), self.high * (1 + e)

    @property
    def point(self):
        return sum(self.interval(self.loss)) / 2

    @property
    def key(self):
        return (
            self.loss,
            self.cost,
            self.k,
            self.a,
            self.dimension,
            tuple(v.mapping for v in self.fits),
        )

    def describe(self, p):
        item = {
            "power": self.k,
            "exponent": self.a,
            "map_unit": list(self.dimension),
            "coefficient_unit": list(self.coefficient),
            "cost": self.cost,
            "error": str(self.loss),
            "point": str(self.point),
            "interval": list(map(str, self.interval(p.tolerance)))
            if self.loss <= p.tolerance
            else None,
            "maps": {},
        }
        for f, d in zip(self.fits, p.domains, strict=True):
            item["maps"][d.name] = f.mapping.describe(d) | {
                "lower": [f.left, str(f.low)],
                "upper": [f.right, str(f.high)],
            }
        return item


def optimum(groups, make):
    """Sweep possible largest lower endpoints. For each prefix maximize all
    local upper endpoints independently. No product of the libraries here.
    """
    data = sorted(((f.low, i, f) for i, g in enumerate(groups) for f in g), key=lambda t: t[0])
    best = {}
    result = None
    for _, batch in groupby(data, key=lambda t: t[0]):
        for _, i, f in batch:
            if i not in best or f.high > best[i].high:
                best[i] = f
        if len(best) == len(groups):
            choice = make(tuple(best[i] for i in range(len(groups))))
            if result is None or choice.key < result.key:
                result = choice
    return result


def join(groups, e):
    """Enumerate exactly the feasible tuples via a closed interval sweep.
    Emit at the last start in each tuple, ordering ties by domain and index.
    """
    from itertools import product

    events = []
    for i, g in enumerate(groups):
        for j, f in enumerate(g):
            l, h = f.low * (1 - e), f.high * (1 + e)
            if l <= h:
                events.extend([(l, 0, i, j), (h, 1, i, j)])
    active = [{} for _ in groups]
    for _, end, i, j in sorted(events):
        if end:
            del active[i][j]
            continue
        active[i][j] = groups[i][j]
        if all(active):
            yield from product(
                *([groups[i][j]] if u == i else g.values() for u, g in enumerate(active))
            )


def search(p):
    all_laws = []
    best = None
    counts = {
        "structures": 0,
        "maps": 0,
        "combinations": 0,
        "sign": 0,
        "pole": 0,
        "symmetry": 0,
        "finite": 0,
    }
    profile = []
    for k, a, dim, coef, totals, cols in structures(p):
        counts["structures"] += 1
        counts["combinations"] += prod(totals)
        groups = []
        for domain, c in zip(p.domains, cols, strict=True):
            kept = []
            for mapping in maps(c, dim, p.terms):
                counts["maps"] += 1
                if any(not mapping.symmetric(i, j) for i, j in domain.exchanges):
                    counts["symmetry"] += 1
                    continue
                result = local(domain, k, a, mapping)
                if isinstance(result, str):
                    counts[result] += 1
                else:
                    kept.append(result)
            groups.append(kept)
        if not all(groups):
            continue
        counts["finite"] += prod(map(len, groups))

        def make(fits, k=k, a=a, dim=dim, coef=coef):
            return Law(k, a, dim, coef, fits)

        solution = optimum(groups, make)
        if best is None or solution.key < best.key:
            best = solution
        start = len(all_laws)
        if solution.loss <= p.tolerance:
            for fits in join(groups, p.tolerance):
                all_laws.append(make(fits))
                check(
                    len(all_laws) <= 4096,
                    "Свыше 4096 решений. Сузьте допуск или добавьте независимые строки",
                )
        profile.append(
            [k, a, list(dim), list(map(len, groups)), str(solution.loss), len(all_laws) - start]
        )
    all_laws.sort(key=lambda law: law.key)
    if all_laws:
        check(best.loss == all_laws[0].loss)
        best = all_laws[0]
    return counts, profile, all_laws, best
