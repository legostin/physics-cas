"""Check orbit coverage, the dimension series, and angular derivatives by other routes."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

import sympy as sp
from mpmath import mp

from physics_cas.polygon_orbit import check, moment, orbit, witness
from physics_cas.shield_fourier import Group

ctx = mp.clone()
ctx.dps = 142


def real(q):
    v = Q(q)
    return ctx.mpf(v.numerator) / v.denominator


@lru_cache(maxsize=8)
def grid(m):
    return [(ctx.cospi(2 * ctx.mpf(j) / m), ctx.sinpi(2 * ctx.mpf(j) / m)) for j in range(m)]


def direct_pair(m, ab):
    """Two mixed partial derivatives at A=B=0 from the unaveraged radii."""
    points = grid(m)
    u = v = ctx.zero
    for x, y in (ab, ab[::-1]):
        for h in range(m):
            a = [points[(j + h) % m] for j, b in enumerate(x) if b]
            b = [points[(j + h) % m] for j, b in enumerate(y) if b]
            base = ctx.fsum(t for t, _ in a)
            da = ctx.fsum(t for _, t in b)
            db = -ctx.fsum(t for _, t in a)
            dab = ctx.fsum(t for t, _ in b)
            u += m * base ** (m - 1) * dab + m * (m - 1) * base ** (m - 2) * da * db
            v += ctx.fsum(c ** (m - 1) * dab - (m - 1) * c ** (m - 2) * s * da for c, s in a)
    return u / (2 * m), v / (2 * m)


def evaluate(m, a):
    h = ctx.fsum(real(x) * ctx.expjpi(2 * ctx.mpf(j) / m) for j, x in enumerate(a))
    check(abs(h.imag) < ctx.mpf("1e-110"))
    return h.real


@lru_cache(maxsize=2)
def all_five():
    g = Group(10, 1, 4)
    rings = [[0, 2, 4, 6, 8], [5, 7, 9, 1, 3]]
    split = {"rings": rings, "sides": 5}
    counts = Counter()
    for u in range(1, 1024):
        mask = [j for j in range(10) if u >> j & 1]
        t = orbit(g, split, mask)
        a, b = direct_pair(5, [[int(i in mask) for i in s] for s in rings])
        check(abs(evaluate(5, t["mixed_power"]) - a) < ctx.mpf("1e-115"))
        check(abs(evaluate(5, t["mixed_product"]) - b) < ctx.mpf("1e-115"))
        expected = "broken" if all(0 < k < 5 for k in t["counts"]) else "protected"
        check(expected == t["status"])
        counts[expected] += 1
        counts["product_only"] += int(abs(a) < ctx.mpf("1e-110") and abs(b) > ctx.mpf("1e-10"))
        counts["permutation"] += int(t["orbit"] == t["permutations"])
    return dict(counts)


def rotations(i, m):
    return [((i << j) | (i >> (m - j))) & ((1 << m) - 1) for j in range(m)]


@lru_cache(maxsize=8)
def count_all(m):
    """For m=p^k, a zero character vector is periodic with step m/p.

    Check every pair by bit intersections. Compress simultaneous rotations
    of the first block only when checking actual cyclotomic witnesses.
    """
    p = int(sp.factorint(m).popitem()[0])
    check(m in (3, 5, 7, 9))
    rot = [rotations(i, m) for i in range(1 << m)]
    masks = [[i >> j & 1 for j in range(m)] for i in range(1 << m)]
    sizes = [len(set(v)) for v in rot]
    counts = Counter()
    for i, r in enumerate(rot):
        for j, s in enumerate(rot):
            if not i and not j:
                continue
            if min(sizes[i], sizes[j]) < m:
                counts["protected"] += 1
                continue
            c = [(i & v).bit_count() for v in s]
            d = [a + c[-k] for k, a in enumerate(c)]
            hit = d != d[m // p :] + d[: m // p]
            counts["product" if hit else "power"] += 1
            if min(r) == i:
                v = [masks[i], masks[j]]
                check(hit == any(map(Q, moment(v)[1])))
                if not hit:
                    a = witness(v)
                    check(any(map(Q, a)))
                    if m == 9:
                        ref = direct_pair(m, v)
                        check(abs(evaluate(m, a) - ref[0]) < ctx.mpf("1e-110"))
                        check(abs(ref[1]) < ctx.mpf("1e-110"))
    check(sum(counts.values()) == 4**m - 1)
    return dict(counts)


def convolution(x, y):
    z = Counter()
    for (i, j), a in x.items():
        for (p, q), b in y.items():
            z[i + p, j + q] += a * b
    return z


def power_sum(k, m):
    """Sum of k-th powers of 4 W_i, as a Laurent polynomial in exp(i A), exp(i B)."""
    return {
        (2 * a - k, 2 * b - k): 2 * m * comb(k, a) * comb(k, b)
        for a in range(k + 1)
        for b in range(k + 1)
        if not (k - a - b) % 2 and (2 * b - k) % m == 0
    }


@lru_cache(maxsize=12)
def laurent(m, n):
    from sympy.polys.matrices import DomainMatrix

    rows = [[] for _ in range(n + 1)]
    rows[0] = [{(0, 0): 1}]
    for k in (2, 4, m, m + 2, 2 * m):
        z = power_sum(k, m)
        for i in range(k, n + 1):
            rows[i].extend(convolution(row, z) for row in rows[i - k])
    result = []
    for data in rows:
        words = {k for r in data for k in r}
        column = {w: i for i, w in enumerate(sorted(words))}
        sparse = {(i, column[w]): a for i, row in enumerate(data) for w, a in row.items() if a}
        rank = DomainMatrix.from_dok(sparse, (len(data), len(words)), sp.ZZ).rank() if words else 0
        result.append(int(rank))
    return result


def burnside(m, n):
    # Count monomials before and after exchanging the polygons.
    a = [0] * (n + 1)
    for j in range(n // m + 1):
        for k in range((n - m * j) // 2 + 1):
            a[m * j + 2 * k] += ((j + 1) * (k + 1) + int(j % 2 == 0 and k % 2 == 0)) // 2
    return [z - (a[i - 4 * m] if i >= 4 * m else 0) for i, z in enumerate(a)]


@lru_cache(maxsize=16)
def angles(scheme):
    return [
        (
            ctx.cospi(2 * real(x)),
            ctx.sinpi(2 * real(x)),
            ctx.cospi(2 * real(y)),
            ctx.sinpi(2 * real(y)),
        )
        for x, y in Group.parse(list(scheme)).nodes()
    ]


def direct(scheme, s, D):
    """Differentiate in the original coordinates λ ∂χ1 and λ ∂χ2."""
    a = s * (D - 1) / 2
    b = -s * (D + 1) / 2
    nodes = angles(tuple(scheme))
    return ctx.fsum(
        (a * p - (a * q) ** 2 - b * u + (b * v) ** 2) * ctx.exp(a * p + b * u)
        for p, q, u, v in nodes
    ) / len(nodes)


def locate(m, root):
    scheme = (2 * m, 1, m - 1)
    s = real(root["s_max"])

    def f(x):
        return direct(scheme, s, -1 + x * s**m)

    a, b = map(real, root["gap"])
    check(f(a) > 0 > f(b))
    x = ctx.findroot(f, (a, b), tol=ctx.mpf("1e-116"), verify=False)
    check(a < x < b and abs(f(x)) < ctx.mpf("1e-125"))
    return {"s": root["s_max"], "one_plus_D": ctx.nstr(x * s**m, 19), "normalized": ctx.nstr(x, 19)}


def audit(results):
    totals = {}
    for m, k in [(3, "three"), (5, "demo"), (7, "seven"), (9, "nine")]:
        r = results[k]
        check(r["geometry"]["sides"] == m)
        h = r["algebra"]["dimensions"]
        check(h == burnside(m, len(h) - 1) == laurent(m, len(h) - 1))
        totals[str(m)] = {"masks": count_all(m), "dimensions": h, "near": locate(m, r["root"])}
    checks = 0
    for r in results.values():
        if r.get("status") != "mixed" or r.get("format") != "physics-cas/polygon/1":
            continue
        w = r["response"]
        a, b = map(real, r["coupling"])
        for d in [a, (a + b) / 2, b]:
            for ratio in [1, 2, 13, 10000]:
                s = real(r["root"]["s_max"]) / ratio
                v = direct(r["scheme"], s, d)
                check(r["chi_sign"] * v >= real(w["lower"]) * s ** w["power"])
                checks += 1
    return {
        "study": "100",
        "digits": ctx.dps,
        "checks": checks,
        "ten": all_five(),
        "polygons": totals,
    }
