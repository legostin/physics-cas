"""One scalar sensor for several exact curves.

An absolute reading error e gives closed intervals of radius e. Their
smallest pairwise centre distance must exceed 2e. At a rational x this
is a witness. On a whole interval, just one close pair suffices to bound
the best possible gap. The pair is allowed to change between intervals.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, pairwise

from .scale_laws import bernstein


def evaluate(row, x):
    a = Q(0)
    for b in reversed(row):
        a = a * x + b
    return a


def diff(a, b):
    from itertools import zip_longest

    row = [i - j for i, j in zip_longest(a, b, fillvalue=Q(0))]
    while len(row) > 1 and row[-1] == 0:
        row.pop()
    return tuple(row)


def halves(b):
    l, r = [b[0]], [b[-1]]
    while len(b) > 1:
        b = tuple((x + y) / 2 for x, y in pairwise(b))
        l.append(b[0])
        r.append(b[-1])
    return tuple(l), tuple(reversed(r))


@dataclass(frozen=True)
class Cell:
    l: Q
    r: Q
    bands: dict

    def ceiling(self):
        return min((max(map(abs, b)), ij) for ij, b in self.bands.items())

    def bisect(self):
        m = (self.l + self.r) / 2
        split = {ij: halves(b) for ij, b in self.bands.items()}
        return [
            Cell(x, y, {ij: b[k] for ij, b in split.items()})
            for k, (x, y) in enumerate(((self.l, m), (m, self.r)))
        ]

    def report(self):
        best, ij = self.ceiling()
        return {
            "slab": [str(self.l), str(self.r)],
            "pair": list(ij),
            "bound": str(best),
            "controls": list(map(str, self.bands[ij])),
        }


def gap(rows, x):
    values = [evaluate(r, x) for r in rows]
    return min(abs(a - b) for a, b in combinations(values, 2))


def place(rows, settings):
    """Branch on the most optimistic cell. Keep exact rationals throughout."""
    left, right, epsilon, budget, error = settings
    pairs = {(i, j): diff(rows[i], rows[j]) for i, j in combinations(range(len(rows)), 2)}

    def cell(l, r):
        return Cell(l, r, {key: bernstein(p, l, r) for key, p in pairs.items()})

    cells = [cell(left, right)]
    lower, neg = max((gap(rows, x), -x) for x in (left, right, (left + right) / 2))
    for step in range(budget + 1):
        i = max(range(len(cells)), key=lambda i: cells[i].ceiling()[0])
        best = cells[i]
        upper = best.ceiling()[0]
        if upper - lower <= epsilon / 2 or step == budget:
            break
        a, b = best.bisect()
        cells[i : i + 1] = [a, b]
        for x in ((a.l + a.r) / 2, (b.l + b.r) / 2):
            lower, neg = max((lower, neg), (gap(rows, x), -x))
    # Rounded up to keep the final rational certificate short. Never
    # let rounding hide a conclusive noise decision or exact optimum.
    unit = epsilon / 4
    cap = upper if upper == lower or upper <= 2 * error else (upper // unit + 1) * unit
    cover = []
    for c in cells:
        if cover:
            merged = cell(cover[-1].l, c.r)
            if merged.ceiling()[0] <= cap:
                cover[-1] = merged
                continue
        cover.append(c)
    return {
        "status": "separated"
        if 2 * error < lower
        else "overlap"
        if cap <= 2 * error
        else "unresolved",
        "precision_met": cap - lower <= epsilon,
        "error": str(error),
        "range": [str(left), str(right)],
        "x": str(-neg),
        "lower": str(lower),
        "upper": str(cap),
        "values": [str(evaluate(row, -neg)) for row in rows],
        "steps": step,
        "cover": [c.report() for c in cover],
    }
