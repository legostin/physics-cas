"""Eliminate a free drift without fitting a period or an epoch."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

from .anchor_geometry import check
from .budget_fit import observations
from .levels_models import interval, number


@dataclass(frozen=True)
class Rate:
    i: int
    j: int
    gap: Q
    short: Q
    long: Q

    @property
    def value(self):
        return self.gap / (self.long if self.gap >= 0 else self.short)

    def record(self):
        return [self.i, self.j, str(self.gap), str(self.short), str(self.long)]

    @classmethod
    def load(cls, s):
        check(isinstance(s, list) and len(s) == 5)
        i, j, *raw = s
        check(i != j and all(type(k) is int and 0 <= k < 10**6 for k in (i, j)))
        gap, a, b = map(number, raw)
        check(0 < a <= b)
        return cls(i, j, gap, a, b)


def order(rows):
    return sorted(rows, key=lambda x: (-x.value, x.i, x.j))


def rates(rows):
    up, down = [], []
    for a, b in combinations(rows, 2):
        short = b[1] - a[2]
        if short <= 0:
            continue
        long = b[2] - a[1]
        up.append(Rate(a[-1], b[-1], b[3] - a[4], short, long))
        down.append(Rate(a[-1], b[-1], a[3] - b[4], short, long))
    return order(up), order(down)


def best(tables, removed):
    picked = []
    for table in tables:
        row = next((c for c in table if c.i not in removed and c.j not in removed), None)
        if row is None:
            return Q(0), ()
        picked.append(row)
    cost = sum(c.value for c in picked) / 2
    return (cost, tuple(picked)) if cost > 0 else (Q(0), ())


def retain(table, q):
    """Keep the best surviving signed slope for *each* mask of up to q losses."""
    selected = set()

    def visit(removed):
        for c in table:
            if c.i not in removed and c.j not in removed:
                selected.add(c)
                if len(removed) < q:
                    for i in (c.i, c.j):
                        visit(removed | {i})
                return

    visit(set())
    return order(selected)


def tolerate(tables, q):
    # For each selected pair of slopes, losing any other row leaves
    # this certificate intact. Branch on at most four indices.
    samples = {}

    def visit(removed):
        value, key = best(tables, removed)
        if not value:
            return value, tuple(sorted(removed))
        indices = sorted({i for c in key for i in (c.i, c.j)})
        samples[key] = (value, indices)
        if len(removed) == q:
            return value, tuple(sorted(removed))
        return min(visit(removed | {i}) for i in indices)

    low, bad = visit(set())
    cover = []
    if low:
        for (up, down), (k, indices) in samples.items():
            cover.append(
                {
                    "ids": indices,
                    "plus": up.record(),
                    "minus": down.record(),
                    "lower": str(k),
                }
            )
    return {"losses": q, "removed": list(bad), "lower": str(low), "cover": cover}


def analyze(spec):
    check(
        isinstance(spec, dict)
        and spec.keys()
        <= {"readings", "jitter", "multiplier", "span", "rates", "losses", "response"}
        and ("readings" in spec) != ("rates" in spec)
    )
    n = spec.get("losses", 0)
    gain = number(spec.get("response", 1))
    check(type(n) is int and 0 <= n <= 2 and gain > 0)
    if "readings" in spec:
        check("span" not in spec)
        rows = observations(
            spec["readings"], number(spec.get("multiplier", 1)), number(spec.get("jitter", 0))
        )
        span = min(c[1] for c in rows), max(c[2] for c in rows)
        tables = rates(rows)
    else:
        check("span" in spec and not {"multiplier", "jitter"} & spec.keys())
        span = interval(spec["span"])
        r = spec["rates"]
        check(
            isinstance(r, dict)
            and r.keys() == {"plus", "minus"}
            and all(isinstance(s, list) and len(s) <= 128 for s in r.values())
        )
        tables = [order(Rate.load(c) for c in r[k]) for k in ("plus", "minus")]
        check(all(c.long <= span[1] - span[0] for table in tables for c in table))
    levels = [tolerate(tables, q) for q in range(n + 1)]
    for level in levels:
        level["slope"] = str(Q(level["lower"]) / gain)
    return {"span": list(map(str, span)), "response": str(gain), "levels": levels}
