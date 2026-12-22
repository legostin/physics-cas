"""Maximum coverage on large log-scale samples with directed integer rounding."""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

import sympy as sp

from .scaling_laws import consensus, require

SCALE = 10**40


@lru_cache(maxsize=20000)
def power(t):
    """Enclose 10^(t/100) without logarithms or floating point."""
    if t < -4000:
        return 0, 1
    q, r = divmod(t + 4000, 100)
    if r == 0:
        v = 10**q
        return v, v
    a = int(sp.integer_nthroot(10 ** (t + 4000), 100)[0])
    return a, a + 1


def parse(text, d):
    require(isinstance(text, str) and len(text) <= 3000000)
    rows = []
    for line in text.splitlines():
        ticks = line.split()
        require(len(ticks) == 2 * d and all(len(t) <= 5 for t in ticks))
        data = list(map(int, ticks))
        require(all(abs(u) <= 1000 for u in data))
        row = tuple(zip(data[::2], data[1::2], strict=True))
        require(all(a <= b for a, b in row))
        rows.append(row)
    require(1 <= len(rows) <= 50000)
    return rows


def endpoint(law, row, j):
    t = row[-1][j]
    w = sum(a * u[1 - j if a >= 0 else j] for a, u in zip(law.powers, row[:-1], strict=True))
    i = law.k * t - w
    return i, i + law.n * (row[law.base][1 - j] - t) if law.n else None


def limits(law, row):
    """Return necessary and sufficient integer bands on the grid SCALE.
    The necessary endpoints bound REAL parameters too (not just the grid).
    """

    def end(j):
        i, u = endpoint(law, row, j)
        a, b = power(i)
        if u is None:
            return a, b
        if u == i:
            return 0, 0
        c, d = power(u)
        return a - d, b - c

    l, u = end(0)
    a, b = end(1)
    return (max(l, 0), b), (max(u, 0), a)


def cover(outer, inner, law=None, rows=None):
    maximum, peak = consensus(outer)
    reached, witness = consensus(inner)
    if maximum > reached and law is not None and peak > 0:
        # A rational grid can miss an isolated algebraic value, even when
        # the two touching bounds have exactly the same pair of exponents.
        j = next(i for i, (l, h) in enumerate(outer) if l == peak and peak <= h)
        value = endpoint(law, rows[j], 0)
        end = inner[j][0]
        for i, (l, h) in enumerate(outer):
            if l <= peak <= h:
                a, b = inner[i]
                if a > peak and endpoint(law, rows[i], 0) != value:
                    break
                if b < end and endpoint(law, rows[i], 1) != value:
                    break
        else:
            return [maximum, maximum, {"ticks": list(value)}]
    return [reached, maximum, None if witness is None else str(Q(witness, SCALE))]


def sample(text, problem, laws, kept):
    rows = parse(text, len(problem.variables))
    require(len(rows) * len(laws) <= 2000000, "Слишком много пар для массовой проверки")
    results = {}
    joint = {}
    for i, law in enumerate(laws):
        outer, inner = zip(*(limits(law, row) for row in rows), strict=True)
        results[str(i)] = cover(outer, inner, law, rows)
        if i in kept:
            l, h = (v * SCALE for v in kept[i])
            joint[str(i)] = cover(
                [(max(a, floor(l)), min(b, ceil(h))) for a, b in outer],
                [(max(a, ceil(l)), min(b, floor(h))) for a, b in inner],
            )
    best = max(v[0] for v in results.values())
    return {
        "count": len(rows),
        "support": results,
        "joint": joint,
        "possible_best": [k for k, v in results.items() if v[1] >= best],
    }
