"""Lower curvature witnesses on triples of disjoint measurement intervals."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, lcm

from .levels_models import number


def check(ok, message="Проверьте постановку задачи budget"):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Limits:
    value: Q
    upper: Q
    middle: Q
    location: str


@dataclass(frozen=True)
class Witness:
    ids: tuple
    sign: int
    heights: tuple
    windows: tuple

    def record(self):
        return [list(self.ids), self.sign, *map(str, self.heights), *map(str, self.windows)]

    @classmethod
    def parse(cls, w):
        check(isinstance(w, list) and len(w) == 10)
        ids, sign, *z = w
        check(type(sign) is int and sign in (-1, 1))
        check(
            isinstance(ids, list)
            and len(ids) == 3
            and all(type(i) is int and 0 <= i < 10**6 for i in ids)
            and len(set(ids)) == 3
        )
        a, c, i, j, u, v, p, q = map(number, z)
        check(i <= j < u <= v < p <= q)
        return cls(tuple(ids), sign, (a, c), (i, j, u, v, p, q))


def fixed(l, r, u, v, a, c):
    """Minimum of 2*(a/(t-l)+c/(r-t))/(r-l) on a closed time gate.

    Only two positive heights can give an interior minimum. Use a
    downward rational enclosure on the square root and an attainable
    upper witness, never a rounded floating-point extremum.
    """
    width = r - l

    def value(t):
        return 2 * (a / (t - l) + c / (r - t)) / width

    at = min((u, v), key=value)
    low = high = value(at)
    kind = "endpoint"
    if (
        a > 0
        and c > 0
        and c * (u - l) ** 2 < a * (r - u) ** 2
        and c * (v - l) ** 2 > a * (r - v) ** 2
    ):
        ac = a * c
        units = 10**28
        root = Q(isqrt(ac.numerator * units**2 // ac.denominator), units)
        low = 2 * (a + c + 2 * root) / width**2
        at = max(u, min(v, l + width * a / (a + root)))
        high = value(at)
        kind = "interior"
    check(low <= high)
    return Limits(low, high, at, kind)


def test(beta, l, r, u, v, a, c):
    """Independent polynomial check, including the interior vertex if relevant."""
    p = beta * (r - l)
    q = 2 * (c - a) - p * (l + r)
    s = 2 * (r * a - l * c) + p * l * r
    if 2 * p * u + q >= 0:
        return p * u * u + q * u + s >= 0
    if 2 * p * v + q <= 0:
        return p * v * v + q * v + s >= 0
    return p > 0 and 4 * p * s >= q * q


def bound(w):
    i, j, u, v, p, q = w.windows
    a, c = w.heights
    options = [(fixed(l, r, u, v, a, c), l, r) for l, r in product((i, j), (p, q))]
    beta = min(t.value for t, _, _ in options)
    if beta <= 0:
        return None
    best, l, r = min(options, key=lambda z: z[0].upper)
    check(all(test(beta, x, y, u, v, a, c) for _, x, y in options))
    return {
        "lower": str(beta),
        "witness": w.record(),
        "sharp": beta == best.upper,
        "corner": [str(l), str(best.middle), str(r)],
        "attained": str(best.upper),
        "location": best.location,
    }


def observations(raw, k, jitter):
    check(isinstance(raw, list) and 3 <= len(raw) <= 192 and k >= 0 and jitter >= 0)
    data = []
    for idx, row in enumerate(raw):
        check(isinstance(row, list) and len(row) in (3, 5))
        t, y, d, *window = map(number, row)
        l, r = window or (t, t)
        check(l <= t <= r and d > 0)
        data.append((t, l - jitter, r + jitter, y - k * d, y + k * d, idx))
    return sorted(data)


def collect(rows):
    """A linear integer prefilter at the central times avoids expensive root searches."""
    unit = lcm(*(z.denominator for row in rows for z in row[:-1]))
    check(unit.bit_length() <= 4096)
    ints = [tuple(int(z * unit) for z in row[:-1]) + (row[-1],) for row in rows]
    for x, y, z in combinations(ints, 3):
        if x[2] >= y[1] or y[2] >= z[1]:
            continue
        left = y[0] - x[0]
        right = z[0] - y[0]
        # Test both signs. A positive minimum has to be positive here too.
        a, c, sign = y[3] - x[4], y[3] - z[4], 1
        if a * right + c * left <= 0:
            a, c, sign = x[3] - y[4], z[3] - y[4], -1
            if a * right + c * left <= 0:
                continue
        t = x[1]
        windows = tuple(Q(b - t, unit) for row in (x, y, z) for b in row[1:3])
        yield Witness((x[-1], y[-1], z[-1]), sign, (Q(a, unit), Q(c, unit)), windows)


def rank(witnesses):
    values = [record for w in witnesses if (record := bound(w)) is not None]
    return sorted(values, key=lambda item: (-Q(item["lower"]), item["witness"][0]))


def robust(records, losses):
    """Certify all erasures by branching only on an actual witness.
    At each node an adversary must hit one of three ids or leave its bound intact.
    """
    used = {}

    def visit(removed):
        for k, t in enumerate(records):
            ids = t["witness"][0]
            if not removed.intersection(ids):
                break
        else:
            return Q(0), removed
        used[k] = t
        if len(removed) == losses:
            return Q(t["lower"]), removed
        return min((visit(removed | {i}) for i in ids), key=lambda r: (r[0], sorted(r[1])))

    val, bad = visit(set())
    # Retain only witnesses necessary to prove the reported lower bound.
    cover = [used[k] for k in sorted(used)] if val else []

    def hits(rows, n):
        if not rows:
            return True
        if not n:
            return False
        return any(
            hits([s for s in rows if i not in s["witness"][0]], n - 1)
            for i in rows[0]["witness"][0]
        )

    for candidate in cover[::-1]:
        trial = cover.copy()
        trial.remove(candidate)
        if not hits(trial, losses):
            cover = trial
    return val, sorted(bad), cover
