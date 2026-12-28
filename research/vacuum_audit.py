"""Independently expand Laurent polynomials, then differentiate the original sum."""

import itertools
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from mpmath import mp

from physics_cas.shield_modes import check


@lru_cache(maxsize=17)
def multiply(n):
    if n == 0:
        return {(0, 0, 0): 1}
    out = Counter()
    for (u, v, i), c in multiply(n - 1).items():
        out[u + 1, v, i + 1] += c
        out[u - 1, v, i + 1] += c
        out[u, v + 1, i] += c
        out[u, v - 1, i] += c
    return out


def nodes(g):
    a, b, k = g
    return tuple((b * r, (r * k + a * m) % (a * b)) for r in range(a) for m in range(b))


@lru_cache(maxsize=128)
def moments(g, end):
    pts = nodes(g)
    size = len(pts)
    check(len(set(pts)) == size)

    @lru_cache(None)
    def mean(u, v):
        phases = Counter((u * x + v * y) % size for x, y in pts)
        check(
            len(set(phases.values())) == 1
            and set(phases) == set(range(0, size, size // len(phases)))
        )
        return len(phases) == 1

    out = defaultdict(lambda: [0, 0, 0])
    for n in range(1, end + 1):
        for (u, v, i), c in multiply(n).items():
            if not (u or v) or not mean(u, v):
                continue
            a = out[n, i]
            a[0] += c * (u + v) ** 2
            a[1] += c * (v * v - u * u)
            a[2] += c * (v - u) ** 2
    return [[i, n - i, *w] for (n, i), w in sorted(out.items())]


def rat(q):
    z = Q(q)
    return mp.mpf(z.numerator) / z.denominator


@lru_cache(maxsize=256)
def angles(g):
    return [
        (
            mp.cospi(rat(Q(2 * x, len(p)))),
            mp.sinpi(rat(Q(2 * x, len(p)))),
            mp.cospi(rat(Q(2 * y, len(p)))),
            mp.sinpi(rat(Q(2 * y, len(p)))),
        )
        for p in [nodes(g)]
        for x, y in p
    ]


@lru_cache(maxsize=1024)
def hessian(g, d, lam, order):
    """Return the normalized Hessian directly from the unexpanded exponential."""
    t = lam**2 * (1 + abs(d))
    a, b = 2 * rat(lam) ** 2 * (rat(d) - 1), -2 * rat(lam) ** 2 * (rat(d) + 1)
    entries = [[], [], []]
    for cu, su, cv, sv in angles(g):
        w = mp.exp(a * cu + b * cv)
        for j, (u, v) in enumerate(((1, 1), (1, -1), (-1, -1))):
            # Original directions ∂x and ∂y give (1,1), (-1,1).
            val = w * ((u * a * su + b * sv) * (v * a * su + b * sv) - u * v * a * cu - b * cv)
            entries[j].append(val)
    z = -factorial(order) / rat(t) ** order / len(nodes(g))
    return tuple(z * mp.fsum(col) for col in entries)


def audit(row, report):
    g = tuple(row["scheme"])
    L = row["start"]
    check(moments(g, row["last"]) == row["walks"])
    check(min(i + j for i, j, *_ in row["walks"]) == L)
    low, high = map(Q, report["coupling"])
    upper = Q(report["input"]["limit"])
    sign = -1 if high < 0 else 1
    cells = row["cells"]
    a, b = map(Q, row["x"])
    check(all(t["x"][1] == s["x"][0] for t, s in itertools.pairwise(cells)))
    check(cells[0]["x"][0] == str(a) and cells[-1]["x"][1] == str(b))
    count = 0
    for cell in cells:
        lo, hi = map(Q, cell["x"])
        for x in {lo, hi, (lo + hi) / 2}:
            d = sign * (1 + x) / (1 - x)
            check(low <= d <= high)
            for lam in (upper, upper / 3):
                t = rat((1 + abs(d)) * lam**2)
                M = hessian(g, d, lam, L)
                for z, h, bounds in zip(M, row["powers"], cell["scaled"], strict=True):
                    check(rat(bounds[0]) <= z / t**h <= rat(bounds[1]))
                A, B, C = M
                det = A * C - B**2
                lower, higher = map(rat, cell["det_scaled"])
                check(lower <= det / t ** cell["det_order"] <= higher)
                if cell["test"] == "saddle":
                    check(det < 0)
                elif cell["test"] != "open":
                    check(det > 0 and A * cell["sign"] < 0)
                    if report["demand"] is not None:
                        excess = 4 * det * (rat(report["demand"]) ** 2 - 1) - (A - C) ** 2
                        check((excess > 0) == (cell["test"] == "clock"))
                    r2 = ((abs(A + C) + mp.sqrt((A - C) ** 2 + 4 * B**2)) / 2) ** 2 / det
                    check(r2 >= rat(cell["frequency_ratio_sq_min"]))
                    if "diagonal_times_ratio_sq_max" in cell:
                        m = 2 * abs(B) / mp.sqrt((A - C) ** 2 + 4 * B**2)
                        check(m <= rat(cell["diagonal_response_max"]))
                        check(m * r2 <= rat(cell["diagonal_times_ratio_sq_max"]))
                count += 1
    return count


def validate_all(table):
    hessian.cache_clear()
    angles.cache_clear()
    with mp.workdps(105):
        count = sum(audit(row, z) for z in table.values() for row in z["groups"])
    unique = hessian.cache_info().misses
    check(unique <= 1024)
    hessian.cache_clear()
    angles.cache_clear()
    return {
        "decimal_digits": 105,
        "direct_checks": count,
        "distinct_sums": unique,
        "taylor_rows": sum(len(r["walks"]) for z in table.values() for r in z["groups"]),
    }
