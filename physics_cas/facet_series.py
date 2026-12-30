"""Outward bounds for the energy and its supporting plane on one face."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from .casimir_shells import check, logarithm, norm, relative, shells
from .escape_bounds import envelope, face
from .evolve_model import point, root
from .vacuum_series import Box

UNIT = 10**82


def coefficients(shape, limit):
    """Coefficients of the product of theta functions with integer arguments."""
    rows = {0: 1}
    for a in sorted(shape, reverse=True):
        nxt = rows.copy()
        for i, z in rows.items():
            for j in range(1, 1 + isqrt((limit - i) // a)):
                m = i + a * j * j
                nxt[m] = nxt.get(m, 0) + 2 * z
        check(len(nxt) <= 150000, "Слишком много слоёв. Уменьшите сетку или cut")
        rows = nxt
    return rows


def grid_root(a, m, p):
    """Integer endpoints in units of 10^-82 for (a/m)^(p/2)."""
    top = a**p * UNIT**2
    bot = m**p
    y = isqrt(top // bot)
    return y, y + int(y * y * bot < top)


def coordinate(z, a, p):
    """Keep a relative enclosure even for a tiny inverse power."""
    r = Q(z, a)
    f = root(r, 48) if p % 2 else point(Q(1))
    return relative(f.scale(r ** (p // 2)))


def divide(a, b):
    check(0 < b.lo and 0 <= a.lo)
    return relative(Box(a.lo / b.hi, a.hi / b.lo))


@lru_cache(maxsize=128)
def series(shape, p, cut):
    """Group a_i*m_i²/level contributions to x_i times the derivative."""
    z = min(shape)
    limit = z * cut
    classes = Counter(shape)
    counts = coefficients(shape, limit)
    log = logarithm(cut)
    tails = envelope(len(shape), p, cut)
    lo = {a: 0 for a in classes}
    hi = lo.copy()
    L = H = 0
    for m, c in counts.items():
        if not m:
            continue
        lower, upper = grid_root(z, m, p)
        L += lower * c
        H += upper * c
        check_sum = 0
        for a, g in classes.items():
            # D log(theta) removes one axis from the product and inserts j².
            w = a * sum(log[k] * counts.get(m - a * k, 0) for k in range(1, 1 + m // a))
            check(w >= 0)
            check_sum += w * g
            lo[a] += lower * w // m
            hi[a] += (upper * w + m - 1) // m
        check(check_sum == c * m)
    total = relative(Box(Q(L, UNIT), Q(H, UNIT) + tails))
    raw = Box(Q(L, UNIT), Q(H, UNIT))
    x = {a: coordinate(z, a, p) for a in classes}
    weights = {a: Box(Q(lo[a], UNIT), Q(hi[a], UNIT)) for a in classes}
    # Equal axes have equal omitted shares. Across all axes they sum to the omitted value.
    planes = {
        a: divide(Box(weights[a].lo, weights[a].hi + tails / classes[a]), x[a]) for a in classes
    }
    check(
        sum(weights[a].lo for a in shape) <= raw.lo <= raw.hi <= sum(weights[a].hi for a in shape)
    )
    return {
        "bins": len(counts) - 1,
        "modes": sum(counts.values()) - 1,
        "head": raw.record(),
        "tail": str(tails),
        "value": total.record(),
        "axes": [
            {
                "square": a,
                "copies": classes[a],
                "x": x[a].record(),
                "share": weights[a].record(),
                "plane": planes[a].record(),
            }
            for a in shape
        ],
    }


def compare(values, shape, p, cut):
    z = series(tuple(shape), p, cut)
    x = [Box(*map(Q, r["x"])) for r in z["axes"]]
    cost = relative(sum((t.scale(a) for t, a in zip(x, values, strict=True)), start=point(Q(0))))
    at_anchor = divide(Box(*map(Q, z["value"])), cost)
    weighted = max(Q(t["plane"][1]) / a for t, a in zip(z["axes"], values, strict=True))
    # A different tangent is valid for each lattice vector. For the omitted
    # modes, use a larger, permutation-invariant set and the equal-radius tangent.
    d = len(shape)
    inner = cut * min(shape) // max(shape)
    prefix = Q(
        sum(
            (c * q.lo * UNIT) // 1
            for c, q in zip(shells(d, inner), norm(p - 4, inner), strict=True)
        ),
        UNIT,
    )
    full = face(d, p, cut)[2].hi
    allowance = full - prefix / d
    check(allowance >= 0)
    alternative = [Q(t["share"][1]) / Q(t["x"][0]) + allowance for t in z["axes"]]
    uniform = max(v / a for v, a in zip(alternative, values, strict=True))
    dual = min(weighted, uniform)
    check(at_anchor.lo <= dual)
    return z | {
        "price": cost.record(),
        "ratio": at_anchor.record(),
        "dual": str(dual),
        "weighted": str(weighted),
        "uniform": str(uniform),
        "outer": {
            "inner": inner,
            "prefix": str(prefix),
            "full": str(full),
            "allowance": str(allowance),
            "prices": list(map(str, alternative)),
        },
    }
