"""Direct signed intersections, localized eigenfunctions and positive integrals."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, isqrt, prod

from mpmath import mp

from physics_cas.casimir_shells import check

from .sumrule_inputs import inputs

ctx = mp.clone()
ctx.dps = 48


def sample(depth, cut, d=9):
    """Fourier Galerkin truncation of a separable local cosine well."""
    n = 2 * cut + 1
    matrix = ctx.zeros(n, n)
    for i in range(n):
        matrix[i, i] = (i - cut) ** 2
        if i:
            matrix[i, i - 1] = matrix[i - 1, i] = -ctx.mpf(depth) / 2
    vals, vecs = ctx.eigsy(matrix)
    powers = [sum(vecs[i, 0] * vecs[i + j, 0] for i in range(n - j)) ** 2 for j in range(4)]
    # Cauchy products over each axis. Both signs count.
    old = [ctx.one] + [ctx.zero] * 12
    for _ in range(d):
        new = [ctx.zero] * 13
        for i in range(13):
            for j, p in enumerate(powers):
                if i + j * j <= 12:
                    new[i + j * j] += old[i] * p * (2 if j else 1)
        old = new
    D = sum(v / (1 + j) for j, v in enumerate(old[1:], 1))
    threshold = (10**6 / ctx.mpf("510998.95069")) ** 2 - 1
    gaps = [v - vals[0] for v in vals if v - vals[0] < threshold]

    def count(room, l):
        if not l:
            return 1
        return sum(count(room - v, l - 1) for v in gaps if room > v)

    return D, count(threshold, d) - 1, vals[1] - vals[0]


@lru_cache(maxsize=4)
def brute(d, limit):
    """Use one integer key per signed vector and actual table lookups.

    In the equation q+p=q' the absolute value of each coordinate
    difference is less than the radix. Reducing modulo the radix and
    dividing recursively proves that a matching key is a true equality.
    """
    r = isqrt(limit)
    radix = 4 * r + 1
    keys = {}

    def step(n, key, l):
        if n == d:
            if l:
                keys[key] = l
            return
        t = isqrt(limit - l)
        for x in range(-t, t + 1):
            step(n + 1, key * radix + x, l + x * x)

    step(0, 0, 0)
    peaks = [{} for _ in range(limit + 1)]
    total = [0] * (limit + 1)
    reps = 0
    for p in combinations_with_replacement(range(2 * r + 1), d):
        b = sum(x * x for x in p)
        if not 0 < b <= 4 * limit:
            continue
        reps += 1
        shift = sum(x * radix**i for i, x in enumerate(p))
        hist = [0] * (limit + 1)
        for key, j in keys.items():
            i = keys.get(key + shift)
            if i:
                hist[max(i, j)] += 1
        ways = (
            2 ** (d - p.count(0)) * factorial(d) // prod(factorial(m) for m in Counter(p).values())
        )
        cost = 0
        for k in range(1, limit + 1):
            cost += hist[k]
            total[k] += cost * ways
            peaks[k][b] = max(peaks[k].get(b, 0), cost)
    n = s = 0
    levels = Counter(keys.values())
    table = {}
    for k in range(1, limit + 1):
        n += levels[k]
        s += levels[k] * k
        check(n * (n - 1) == total[k])
        table[k] = (n, s, peaks[k])
    return table, {"representatives": reps, "vectors": len(keys), "ordered_pairs": total[limit]}


def verify_row(row):
    groups = row["frames"]
    top = groups[-1]["degree"]
    table, meta = brute(row["axes"], top)
    ratio = Q(row["mass_sq_ratio"])
    for f in groups:
        n, s, counts = table[f["degree"]]
        check((n, s) == (f["count"], f["squares"]))
        check(max((1 + b * ratio) * m for b, m in counts.items()) == Q(f["overlap"]))
    for w in row["windows"]:
        z = Q(w["inverse_s"])
        for item in w["charges"]:
            D = Q(item["direct_max"])
            best = 0
            for f in groups:
                if f["degree"] > w["degree"]:
                    continue
                a = (f["count"] - Q(f["loss"]) * D) * (1 - 4 * z) - 4 * z * Q(f["cost"])
                x = Q(f["overlap"]) * D
                if a > 0 and 4 * z < 1:
                    # Positive root of h + sqrt(x*h) = a.
                    root = (ctx.sqrt(ctx.mpf(str(a + x / 4))) - ctx.sqrt(ctx.mpf(str(x))) / 2) ** 2
                    best = max(best, int(ctx.ceil(root - ctx.mpf("1e-35"))))
            check(best == item["partners"])
    return meta


def localization():
    points = []
    for v in (0, "0.01", "0.1", "0.3", 1, 2, 3, 6, 9):
        a, n, g = sample(v, 12)
        b, m, h = sample(v, 18)
        check(n == m and abs(a - b) < ctx.mpf("1e-15") and abs(g - h) < ctx.mpf("1e-15"))
        check(m or b > 17)
        points.append(
            {
                "potential": str(v),
                "direct": ctx.nstr(b, 10),
                "states": m,
                "first_gap_sq": ctx.nstr(h, 10),
            }
        )
    return points


@lru_cache(maxsize=6)
def nodes(size):
    x, w = ctx.gauss_quadrature(size, "legendre")
    return tuple(((t + 1) / 2, y / 2) for t, y in zip(x, w, strict=True))


def kernel(s, rule):
    return ctx.fsum(w * x * x * (1 - x) / (x * x + s * (1 - x)) for x, w in rule)


def dispersive(edge, sizes, kinetic, order):
    # Uniform charged states in the reference torus. Change variables to
    # pair speed to remove the square-root threshold in the R-ratio.
    rule = nodes(order)
    coeff = (1 / (138 * ctx.pi)) ** 2 / 3
    maximum = (ctx.mpf(edge) / ctx.mpf("510998.95069")) ** 2
    result = ctx.zero
    count = 0
    for j, n in sizes.items():
        minimum = 4 * (1 + j * kinetic)
        if minimum >= maximum:
            continue
        top = ctx.sqrt(1 - minimum / maximum)
        for x, w in rule:
            v = top * x
            s = minimum / (1 - v * v)
            k = kernel(s, rule)
            check(k > 5 / (24 * (1 + s)))
            result += n * top * w * v * v * (3 - v * v) * k / (1 - v * v)
        count += n
    return count, coeff * result


def audit(results):
    meta = {}
    for k in inputs():
        for r in results[k]["rows"]:
            counts = verify_row(r)
            if k == "joint" or k == "axis":
                meta[k] = counts
    table, _ = brute(9, 8)
    sizes = {i: t[0] - (table[i - 1][0] if i > 1 else 0) for i, t in table.items()}
    integrals = []
    for key in ("joint", "stiff", "higher", "far"):
        a = results[key]
        for i, w in enumerate(a["rows"][0]["windows"]):
            limit = w["edge_ev"]
            v = a["input"]["stiffness"]
            m, x = dispersive(limit, sizes, v, 24)
            n, y = dispersive(limit, sizes, v, 48)
            check(n == m and abs(x - y) < ctx.mpf("1e-12") * max(ctx.one, abs(y)))
            for row in a["rows"]:
                t = row["windows"][i]
                check(y >= ctx.mpf(t["magnetic"]["lower"]))
                check(t["charges"][0]["partners"] <= m)
            integrals.append(
                {
                    "edge_ev": limit,
                    "stiffness": v,
                    "uniform_states": m,
                    "vacuum": ctx.nstr(y, 12),
                    "error_proxy": ctx.nstr(abs(x - y), 4),
                }
            )
    return {
        "study": "097",
        "counts": meta,
        "digits": ctx.dps,
        "local": localization(),
        "uniform": integrals,
    }
