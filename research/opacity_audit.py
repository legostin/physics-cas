"""Independent packed polynomial, endpoint and explicit-spectrum checks."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, isqrt, prod

from mpmath import mp

from physics_cas.casimir_shells import check
from physics_cas.levels_models import number

from .opacity_inputs import exports, inputs

ctx = mp.clone()
ctx.dps = 65


def counts(d, k):
    """Signed shell counts by direct partitions into squares."""
    a = [0] * (k + 1)
    for p in combinations_with_replacement(range(isqrt(k) + 1), d):
        u = sum(x * x for x in p)
        if u <= k:
            a[u] += orbit(p)
    return a


def orbit(p):
    return (
        (1 << (len(p) - p.count(0)))
        * factorial(len(p))
        // prod(factorial(i) for i in Counter(p).values())
    )


@lru_cache(maxsize=6)
def packed(d, k):
    """Kronecker substitution: multiply all coordinate factors as integers.

    The radix exceeds the contribution of all signed vectors combined.
    Two squared lengths can each reach 2k before the common truncation.
    """
    r = isqrt(k)
    bits = ((2 * r + 1) ** d).bit_length()
    step = 2 * k + 1
    mask = (1 << bits) - 1
    line = (1 << (bits * (k + 1))) - 1
    town = sum(line << (step * bits * i) for i in range(k + 1))
    factors = []
    for x in range(2 * r + 1):
        factors.append(
            sum(1 << (bits * (i * i + step * (i + x) ** 2)) for i in range(-r, r - x + 1))
        )

    @lru_cache(maxsize=12000)
    def value(p):
        if not p:
            return 1
        return (value(p[1:]) * factors[p[0]]) & town

    sizes = counts(d, k)
    rows = []
    total = 0
    reps = 0
    for p in combinations_with_replacement(range(2 * r + 1), d):
        m = sum(x * x for x in p)
        if not 0 < m <= 4 * k:
            continue
        reps += 1
        term = value(p)
        if not term:
            continue
        sparse = []
        for i in range(1, k + 1):
            v = (term >> (i * bits * step)) & line
            if not v:
                continue
            for j in range(1, k + 1):
                a = (v >> (bits * j)) & mask
                if a:
                    sparse.append((i, j, a))
        if sparse:
            rows.append((m, tuple(sparse)))
            total += orbit(p) * sum(a for _, _, a in sparse)
    n = sum(sizes[1:])
    check(total == n * (n - 1))
    value.cache_clear()
    return (
        sizes,
        rows,
        {"axes": d, "degree": k, "types": reps, "columns": n, "ordered_pairs": total},
    )


@lru_cache(maxsize=256)
def intersection(d, limit, k, weights):
    sizes, rows, _ = packed(d, limit)
    # Encode rational shell weights in a common integer unit.
    m = prod(v.denominator for v in set(weights))
    a = [0] + [int(t * m) for t in weights] + [0] * (limit - k)
    best = {}
    for j, row in rows:
        t = sum(a[x] * a[y] * n for x, y, n in row)
        if t > best.get(j, 0):
            best[j] = t
    return sizes[1 : k + 1], [(j, Q(t, m * m)) for j, t in best.items()]


def peak(d, limit, w, q):
    k = w["degree"]
    weights = tuple(map(Q, w["weights"]))
    sizes, pairs = intersection(d, limit, k, weights)
    check(sizes == w["sizes"])
    h = Q(w["reach"])
    c = max(a * (1 + j / (4 * k * h * h * q * q)) for j, a in pairs)
    check(c == Q(w["overlap"]))


def decimal(t):
    return ctx.mpf(str(t))


def planck(z):
    return ctx.sqrt(
        decimal("6.62607015e-34")
        * 299792458**5
        / (16 * ctx.pi**2 * decimal(z["gravity"]) * decimal("1.602176634e-19") ** 2)
    )


def strength(y, levels, m, b):
    """Direct sum at energy squared in units of M²."""
    value = ctx.zero
    for j, n in enumerate(levels):
        if j and n:
            v = 1 - 4 * (m + b * j) / y
            if v > 0:
                value += n * ctx.sqrt(v) * (3 - v) / 2
    return value


def uniform(z):
    r = z["rows"][0]
    s = z["input"]
    v = r["flat"]
    n, d = r["dimension"], z["wrapped"]
    M = decimal(r["momentum_ev"])
    m = (decimal(s["electron_ev"][1]) / M) ** 2
    b = decimal(s["stiffness"])
    g = (planck(z) ** 2 / (M * M * (2 * ctx.pi) ** n)) ** (ctx.one / (n + 2))
    lo, hi = map(decimal, v["gravity_ev"])
    check(lo <= M * g <= hi)
    x, y = map(decimal, v["crossing"])
    sizes = counts(d, 24)

    def ratio(f):
        return strength((g * f) ** 2, sizes, m, b)

    check((y * g / 2) ** 2 < m + 24 * b)
    t = decimal(z["ratio_limit"])
    check(ratio(x) < t < ratio(y))
    for _ in range(90):
        c = (x + y) / 2
        if ratio(c) < t:
            x = c
        else:
            y = c
    ans = {"crossing": ctx.nstr((x + y) / 2, 15), "gravity_ev": ctx.nstr(M * g, 15)}
    if (g / 2) ** 2 < m + 24 * b:
        ans["loop_at_gravity"] = ctx.nstr(ratio(1) / (3 * decimal(s["inverse_alpha"])), 15)
    return ans


def grid(z, r):
    """Evaluate the continuous bound in independently computed physical units."""
    s = z["input"]
    n = r["dimension"]
    eta = decimal(r["search"]["fraction"])
    A = planck(z) ** 2 / (2 * ctx.pi) ** n
    M = decimal(r["momentum_ev"])
    m = decimal(s["electron_ev"][1])
    a = decimal(s["gravity_floor"])
    h = decimal(s["momentum_floor"])
    xmax = (M**2 / A) ** (ctx.one / (n + 2))
    b = decimal(s["stiffness"]) * ctx.exp(2 * decimal(z["log_radius"]))
    T = 3 * decimal(s["absorption"]) * decimal(s["inverse_alpha"])
    D = decimal(s["direct"])
    left = ctx.zero
    total = 0
    margin = ctx.inf
    for item in r["search"]["pieces"]:
        (l, _), (u, _) = item["endpoints"]
        if not total:
            left = decimal(l)
        check(left == decimal(l))
        right = decimal(u)
        w = r["search"]["witnesses"][str(item["trial"])]
        peak(z["axes"], s["max_degree"], w, number(s["probe"]))
        t = decimal(w["center"])
        k = w["degree"]
        radius = decimal(w["reach"])
        p = decimal(s["probe"])
        c = decimal(w["overlap"])
        N = B = H = V = ctx.zero
        for j, (modes, wj) in enumerate(zip(w["sizes"], w["weights"], strict=True), 1):
            weight = decimal(wj)
            N += modes * weight
            B += modes * weight * j
            H = max(H, weight * (1 + j / (4 * k * (p * radius) ** 2)))
            V += modes * max(0, weight - t) ** 2
        bound = t * T + ctx.sqrt(T * (V + D * c))
        for j in range(65):
            x = left + (right - left) * j / 64
            y = min(1 / a**2, m**2 / (A * x**n))
            if h:
                y = min(y, (x / h) ** 2)
            cost = (1 - 4 * y / eta**2) * (N - H * D) - 4 * b * B * (x / eta) ** 2
            check(
                cost > bound
                and eta**2 > 4 * k * (x * radius) ** 2 * ctx.exp(2 * decimal(z["log_radius"]))
            )
            total += 1
            margin = min(margin, cost - bound)
        left = right
    check(left >= xmax)
    return total, margin


def audit(results):
    samples = 0
    margin = ctx.inf
    count = 0
    measurements = {}
    order = set()
    for key in inputs():
        z = results[key]
        if key in exports():
            count += sum(r["cases"] for r in z["rows"])
            sign = z["input"]["source"]["source"]["sign"]
            scheme = z["input"]["source"]["source"]["source"]["scheme"]
            order.add((sign, tuple(scheme)))
        else:
            measurements[key] = uniform(z)
        for r in z["rows"]:
            if r["search"]["pieces"]:
                n, a = grid(z, r)
                samples += n
                margin = min(margin, a)
    check(count == 512 and len(order) == 8 and margin > 0)
    return {
        "study": "098",
        "classes": count,
        "digits": ctx.dps,
        "samples": samples,
        "smallest_trace_margin": ctx.nstr(margin, 10),
        "lattice": [packed(d, 18)[2] for d in (6, 9)],
        "uniform": measurements,
    }
