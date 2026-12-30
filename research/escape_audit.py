"""Poisson-split quadrature and checks of all primal/dual witnesses."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, prod

from physics_cas.casimir_shells import check
from physics_cas.escape_game import game

from .escape_inputs import inputs
from .hessian_audit import ctx, grid, logtheta, val, within


@lru_cache(maxsize=512)
def theta(u):
    return logtheta(ctx.pi * ctx.exp(u))[0]


@lru_cache(maxsize=128)
def cube(d, p, order):
    """Mellin integral split at pi. Poisson reflection moves the small-time half."""
    s = val(p) / 2
    h = s - val(d) / 2
    part = 1 / h - 1 / s
    for x, w in grid(order):
        part += w * (ctx.exp(s * x) + ctx.exp(-h * x)) * (theta(x) ** d - 1)
    return ctx.pi**s * part / ctx.gamma(s)


def anisotropic(h, p, order):
    """The same integral for moderate nonzero shifts with sum zero."""
    check(sum(h) == 0)
    s = val(p) / 2
    q = s - val(len(h)) / 2
    v = 1 / q - 1 / s
    for x, w in grid(order):
        for sign, r in ((1, s), (-1, -q)):
            t = ctx.pi * ctx.exp(x)
            prodtheta = ctx.one
            for y in h:
                a = ctx.exp(-t * ctx.exp(sign * 2 * val(y)))
                prodtheta *= 1 + 2 * sum(a ** (j * j) for j in range(1, 18))
            v += w * ctx.exp(r * x) * (prodtheta - 1)
    return ctx.pi**s * v / ctx.gamma(s)


def certify(z):
    p = z["power"]
    n = z["n"]
    previous = ctx.zero
    for t in z["faces"]:
        d = t["d"]
        v = cube(d, p, 116) / d
        check(within(v, t["per_axis"]) and v > previous)
        previous = v
    c = cube(n - 1, p, 116) / (n - 1)
    check(within(c, z["critical"]))
    check(within(cube(n, p, 116) - c * n, z["constant"]))
    if n + 4 == p:
        x = val(p) / 2
        check(within(c * ctx.gamma(x) / (32 * ctx.pi ** (x + 4)), z["physical"]))
    if "ray" in z:
        k = z["ray"]["shrinking"]
        check(val(z["ray"]["negative_lower"]) <= cube(k, p, 116))
        check(Q(z["ray"]["positive"]) < Q(z["ray"]["negative_lower"]))
    return {"n": n, "power": p, "critical": ctx.nstr(c, 26), "cube": ctx.nstr(cube(n, p, 116), 26)}


def rate(v, x):
    return -sum(a * b for a, b in zip(v, x, strict=True))


def check_game(z):
    w = [list(map(Q, t)) for t in z["input"]["powers"]]
    n = len(w[0])
    records = []
    for a in z["facets"]:
        x = list(map(Q, a["direction"]))
        i = a["axis"]
        r = Q(a["rate"])
        check(min(x) == x[i] == -1 and sum(x) == 0 and max(rate(t, x) for t in w) == r)
        y = list(map(Q, a["mix"]))
        check(sum(y) == 1 and min(y) >= 0)
        # Check the aggregate row against every vertex of the normalized facet.
        c = [-rate(col, y) for col in zip(*w, strict=True)]
        dual = []
        for j in range(n):
            if j == i:
                continue
            corner = [Q(n - 1) if k == j else Q(-1) for k in range(n)]
            dual.append(rate(c, corner))
        check(min(dual) == r and list(map(str, dual)) == a["dual_values"])
        records.append(r)
    if "ray" in z:
        x = list(map(Q, z["ray"]["direction"]))
        check(max(rate(t, x) for t in w) == z["input"]["power"])
    check(str(min(records)) == z["rate"])
    return min(
        max(rate(t, [Q(-1) if q == j else Q(1, n - 1) for q in range(n)]) for t in w)
        for j in range(n)
    )


def subsets():
    checked = 0
    for n in range(2, 8):
        for k in range(1, n):
            # One facet suffices since all subsets are included.
            rows = [
                [Q(2 * k - 2 * n * (j in t)) for j in range(1, n)]
                for t in combinations(range(n), k)
            ]
            x, _, _, _ = game(rows)
            check(x == Q(2 * (n - k), n - 1) and len(rows) == comb(n, k))
            checked += 1
    return checked


def chord():
    count = 0
    for n in range(2, 10):
        for r in (1, 3, 5):
            x = [val(1) + val((r * i * i + 5 * i) % 13) / 7 for i in range(n)]
            u = sum(x) / n
            g = prod(x) ** (ctx.one / n)
            for k in range(1, n + 1):
                y = sum(prod(t) ** (ctx.one / k) for t in combinations(x, k)) / comb(n, k)
                check(y <= (u * (n - k) + g * (k - 1)) / (n - 1) + ctx.mpf("1e-86"))
                count += 1
    return count


def audit(r):
    prices = {}
    games = {}
    for key in inputs():
        entry = r[key]
        if "facets" in entry:
            games[key] = str(check_game(entry))
        for a in entry.get("groups", [entry]):
            if "faces" in a:
                prices[a["n"], a["power"]] = certify(a)
    probes = []
    for t in (Q(1, 10), Q(1, 4), Q(1, 2)):
        h = [-t, -t, 2 * t]
        n, p = 3, 7
        c = cube(2, p, 116) / 2
        value = anisotropic(h, p, 88)
        check(abs(value - anisotropic(h, p, 116)) < ctx.mpf("1e-27"))
        jump = sum(ctx.exp(-p * val(x)) for x in h) - n
        ratio = (value - cube(n, p, 116)) / jump
        check(0 < ratio < c)
        probes.append(
            {"h": list(map(str, h)), "ratio": ctx.nstr(ratio, 22), "upper": ctx.nstr(c, 22)}
        )
    return {
        "integrals": [prices[k] for k in sorted(prices)],
        "axis_rates": games,
        "families": subsets(),
        "mean_tests": chord(),
        "shape_checks": probes,
        "nodes": 116,
        "working_digits": ctx.dps,
    }
