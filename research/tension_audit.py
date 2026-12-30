"""Resolve tiny Fourier coefficients by direct heat integrals at finite displacements."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from mpmath import mp

from physics_cas.casimir_shells import check

ctx = mp.clone()
ctx.dps = 85


@lru_cache(maxsize=4)
def nodes(order):
    z, w = ctx.gauss_quadrature(order, "legendre")
    return tuple((1 + (x + 1) / 2, y / 2) for x, y in zip(z, w, strict=True))


@lru_cache(maxsize=6)
def direct(order, side=20):
    """A discrete transform of two unsymmetrized subtori on the actual x grid.

    The averaging translations permute this grid. At invariant frequencies,
    averaging the copies leaves exactly the coefficient of the original mask.
    """
    check(side % 10 == 0)
    x = ctx.one / 40000
    cos = [ctx.cospi(2 * ctx.mpf(i) / side) for i in range(side)]
    pairs = sorted(
        {
            tuple(sorted((min(i, side - i), min(j, side - j))))
            for i in range(side)
            for j in range(side)
        }
    )
    where = {p: k for k, p in enumerate(pairs)}
    radii = [x * (cos[i] + cos[j]) / 2 for i, j in pairs]
    pos = [ctx.pi * ctx.exp(2 * t) for t in radii]
    neg = [ctx.pi * ctx.exp(-2 * t) for t in radii]
    step = side // 10

    def indices(u, v, mask):
        pair = []
        for h in mask:
            a = (u + step * h) % side
            b = (v + step * 4 * h) % side
            pair.append(where[tuple(sorted((min(a, side - a), min(b, side - b))))])
        return tuple(sorted(pair))

    keep = []
    for i in range(side):
        for j in range(side):
            opposite = (-i % side, -j % side)
            if (i, j) <= opposite:
                keep.append((i, j, 1 if (i, j) == opposite else 2))
    sets = {6: (0, 2, 4, 5, 6, 8), 9: (0, 1, 2, 3, 4, 6, 7, 8, 9)}
    paths = {d: [indices(i, j, mask) for i, j, _ in keep] for d, mask in sets.items()}
    groups = {d: sorted(set(paths[d])) for d in paths}
    vol = {p: ctx.exp(ctx.fsum(radii[j] for j in p)) for ps in groups.values() for p in ps}
    vals = {p: ctx.mpf("0.5") - vol[p] / (2 + ctx.mpf(len(p)) / 2) for p in vol}
    for j in range(6):
        for s, t in nodes(order):
            u = s * 2**j
            w = t * 2**j
            left = [ctx.jtheta(3, 0, ctx.exp(-u * h)) for h in pos]
            right = [ctx.jtheta(3, 0, ctx.exp(-u * h)) for h in neg]
            for d, ps in groups.items():
                start = w * u ** (1 + ctx.mpf(d) / 2)
                end = w / u**3
                for p in ps:
                    a = b = ctx.one
                    for k in p:
                        a *= left[k]
                        b *= right[k]
                    vals[p] += start * vol[p] * (a - 1) + end * (b - 1)
    out = {}
    for d in sets:
        for a, b in ((2, 2), (0, 5), (2, -3), (4, -1), (6, 1), (4, 4)):
            raw = ctx.fsum(
                q * cos[(a * u + b * v) % side] * vals[k]
                for (u, v, q), k in zip(keep, paths[d], strict=True)
            )
            amp = (
                raw
                * factorial(abs(a))
                * factorial(abs(b))
                / ((x / 4) ** (abs(a) + abs(b)) * side**2)
            )
            out[d, a, b] = -amp / (32 * ctx.pi**4)
    return out


def real(q):
    t = Q(q)
    return ctx.mpf(t.numerator) / t.denominator


def homogeneity(d):
    """When every log changes by r the exact potential scales as exp(-4r)."""
    from physics_cas.casimir_shells import prefactor, spectrum
    from physics_cas.tension_ewald import ZERO, coefficient
    from physics_cas.tension_waves import partitions

    finite, rest = spectrum(d, 192)
    a = prefactor(d)
    lower, upper = a.lo * finite.lo, a.hi * (finite.hi + rest)
    values = []
    for k in range(1, 9):
        c = ZERO
        for p in partitions(k):
            c += coefficient(d, 48, 96, p).scale(d ** len(p))
        approx = c.scale(Q(-factorial(k), (-4) ** k))
        check(lower < approx.lo <= approx.hi < upper)
        values.append((approx.lo + approx.hi) / 2)
    gap = max(values) - min(values)
    check(gap < Q("1e-11"))
    return {"degrees": len(values), "value": ctx.nstr(real(values[0]), 14), "spread_below": "1e-11"}


@lru_cache(maxsize=2)
def symmetric():
    """Sample orbit power sums directly, without multiplying any Laurent series."""
    from sympy.utilities.iterables import partitions

    side = 20
    cos = [ctx.cospi(2 * ctx.mpf(i) / side) for i in range(side)]
    grid = [(i, j) for i in range(side) for j in range(side)]
    waves = [
        (i, j)
        for i in range(9)
        for j in range(-8, 9)
        if 0 < i + abs(j) <= 8 and (i or j > 0) and (i + 4 * j) % 10 == 0
    ]
    fourier = {w: [cos[(w[0] * a + w[1] * b) % side] / side**2 for a, b in grid] for w in waves}
    out = {}
    for mask in [(0, 2, 4, 5, 6, 8), (0, 1, 2, 3, 4, 6, 7, 8, 9)]:
        points = [
            [2 * (cos[(a + 2 * j) % side] + cos[(b + 8 * j) % side]) for j in mask] for a, b in grid
        ]
        sums = {k: [ctx.fsum(x**k for x in v) for v in points] for k in range(1, 9)}
        for k in range(1, 9):
            rows = []
            for e in partitions(k):
                vs = [sums[t] for t in Counter(e).elements()]
                vals = [ctx.fprod(a) for a in zip(*vs, strict=True)]
                f = {}
                for w in waves:
                    if sum(map(abs, w)) > k or (k - sum(w)) % 2:
                        continue
                    t = ctx.fdot(vals, fourier[w])
                    z = int(ctx.nint(t))
                    check(abs(t - z) < ctx.mpf("1e-65"))
                    f[w] = z
                rows.append(f)
            out[len(mask), k] = rows
    return out


def independent_spaces(report):
    from sympy import Matrix

    rows = symmetric()
    checks = 0
    for s in report["spaces"]:
        k = s["order"]
        if not s["waves"]:
            check(s["rank"] == 0)
            continue
        all_rows = [
            [r.get(tuple(w), 0) for w in s["waves"]]
            for d in [6, 9]
            for i in range(k, 0, -2)
            for r in rows[d, i]
        ]
        reduced, pivots = Matrix(all_rows).rref()
        checks += len(all_rows)
        check(s["rows"] == len(all_rows) and list(pivots) == s["pivots"])
        check([[str(x) for x in reduced.row(i)] for i in range(len(pivots))] == s["basis"])
    return checks


def audit(results):
    r = results["demo"]
    vals = direct(32)
    other = direct(36, 30)
    data = []
    for row in r["rows"]:
        for d, v in zip((6, 9), row["shapes"], strict=True):
            key = (d, *row["wave"])
            c = vals[key]
            lo, hi = map(real, v["value"])
            check(lo < c < hi and lo < other[key] < hi)
            check(abs(c - other[key]) < ctx.mpf("1e-30"))
            data.append({"wave": row["wave"], "dimension": d, "scaled": ctx.nstr(c, 22)})
    check(len(data) == len(vals) == 12)
    return {
        "study": "099",
        "integral": {
            "grids": [[20, 32], [30, 36]],
            "digits": ctx.dps,
            "x": "1/40000",
            "difference_below": "1e-30",
            "values": data,
        },
        "isotropic": {str(d): homogeneity(d) for d in (6, 9)},
        "sampled_span_rows": independent_spaces(r),
    }
