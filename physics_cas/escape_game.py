"""Find the least protected exponential direction at fixed volume by rational duality."""

from fractions import Fraction as Q
from math import comb

from .casimir_shells import check
from .escape_bounds import check_setup, face
from .levels_models import number


def mix(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def probability(v):
    check(sum(v) == 1 and min(v) >= 0)


def game(rows):
    """An all-positive matrix game, solved from the slack basis with Bland's rule."""
    m = len(rows)
    n = len(rows[0])
    shift = 1 - min(map(min, rows))
    t = [
        [Q(x + shift) for x in row] + [Q(i == j) for j in range(m)] + [Q(1)]
        for i, row in enumerate(rows)
    ]
    t.append([Q(-1)] * n + [Q(0)] * (m + 1))
    basis = list(range(n, n + m))
    for pivots in range(10000):
        col = next((j for j, x in enumerate(t[-1][:-1]) if x < 0), None)
        if col is None:
            break
        _, _, r = min(
            (row[-1] / row[col], basis[i], i) for i, row in enumerate(t[:-1]) if row[col] > 0
        )
        t[r] = [x / t[r][col] for x in t[r]]
        for i, row in enumerate(t):
            if i == r or not (a := row[col]):
                continue
            t[i] = [x - a * y for x, y in zip(row, t[r], strict=True)]
        basis[r] = col
    else:
        raise ValueError("Слишком много шагов симплексного метода")
    z = t[-1][-1]
    check(z > 0)
    dual = [x / z for x in t[-1][n:-1]]
    primal = [Q(0)] * n
    for i, j in enumerate(basis):
        if j < n:
            primal[j] = t[i][-1] / z
    probability(primal)
    probability(dual)
    value = 1 / z - shift
    check(max(mix(primal, row) for row in rows) == value)
    check(min(mix(dual, col) for col in zip(*rows, strict=True)) == value)
    return value, primal, dual, pivots


def facet(w, i):
    n = len(w[0])
    matrix = [[sum(u) - n * x for j, x in enumerate(u) if i != j] for u in w]
    rate, z, dual, pivots = game(matrix)
    z.insert(i, Q(0))
    h = [n * x - 1 for x in z]
    check(sum(h) == 0 and h[i] == min(h) == -1)
    exponents = [-mix(h, u) for u in w]
    check(max(exponents) == rate)
    active = [j for j, t in enumerate(exponents) if t == rate]
    return {
        "axis": i,
        "rate": str(rate),
        "direction": list(map(str, h)),
        "shrinking": h.count(-1),
        "active": active,
        "mix": list(map(str, dual)),
        "dual_values": [str(mix(dual, c)) for c in zip(*matrix, strict=True)],
        "pivots": pivots,
    }


def powers(s):
    check(s.keys() == {"mode", "power", "cut", "powers", "prices"})
    raw = s["powers"]
    check(isinstance(raw, list) and 1 <= len(raw) <= 64 and isinstance(raw[0], list))
    n = len(raw[0])
    p = s["power"]
    cut = s["cut"]
    check_setup(n, p, cut)
    check(n <= 24 and all(isinstance(a, list) and len(a) == n for a in raw))
    check(isinstance(s["prices"], list) and len(s["prices"]) == len(raw))
    w = [list(map(number, a)) for a in raw]
    check(
        all(
            max(c.numerator.bit_length(), c.denominator.bit_length()) <= 32
            for row in w
            for c in row
        )
    )
    prices = list(map(number, s["prices"]))
    check(min(prices) > 0)
    facets = [facet(w, i) for i in range(n)]
    smallest = min(Q(r["rate"]) for r in facets)
    axis = next(t["axis"] for t in facets if Q(t["rate"]) == smallest)
    out = {"n": n, "rate": str(smallest), "axis": axis, "facets": facets}
    if smallest != p:
        return out | {"status": "escape" if smallest < p else "confined"}
    # At equality exponential rates alone need not decide the sign.
    critical = face(n - 1, p, cut)[2]
    exact = all(all(Q(x) == p for x in t["dual_values"]) for t in facets)
    need = []
    for j in range(len(w)):
        costs = [Q(t["mix"][j]) for t in facets]
        need.append(critical.hi * (sum(costs) if exact else n * max(costs)))
    out |= {
        "critical": critical.record(),
        "simultaneous": exact,
        "sufficient": list(map(str, need)),
    }
    for t in facets:
        if Q(t["rate"]) != p:
            continue
        k = t["shrinking"]
        cost = sum(prices[j] for j in t["active"])
        gain = k * face(k, p, cut)[2].lo
        t.update(price=str(cost), negative_lower=str(gain))
        if cost < gain:
            return out | {"axis": t["axis"], "status": "escape"}
    good = all(x >= y for x, y in zip(prices, need, strict=True))
    if not good:
        # A vertex of the optimal face can collapse several cycles at once.
        # Test its barycentric direction too, where only one cycle shrinks fastest.
        for i in range(n):
            h = [Q(-1) if j == i else Q(1, n - 1) for j in range(n)]
            rates = [-mix(h, u) for u in w]
            if max(rates) != p:
                continue
            active = [j for j, x in enumerate(rates) if x == p]
            cost = sum(prices[j] for j in active)
            gain = face(1, p, cut)[2].lo
            if cost < gain:
                ray = {
                    "direction": list(map(str, h)),
                    "active": active,
                    "shrinking": 1,
                    "negative_lower": str(gain),
                    "positive": str(cost),
                }
                return out | {"axis": i, "ray": ray, "status": "escape"}
    return out | {"status": "bounded" if good else "open"}


def flux(n, k, p, q):
    check(type(n) is int and 2 <= n <= 128 and type(k) is int and 1 <= k < n)
    check(type(p) is int and n < p <= n + 128 and q > 0)
    rate = q * Q(n - k, n - 1)
    return {
        "n": n,
        "size": k,
        "powers": comb(n, k),
        "rate": str(rate),
        "critical_power": str(Q(p * (n - 1), n - k)),
        "direction": ["-1"] + [str(Q(1, n - 1))] * (n - 1),
        "status": "escape" if rate < p else "confined" if rate > p else "open",
    }
