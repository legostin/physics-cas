"""A gap test excluding all additional stationary offsets of the five radii."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache

from .casimir_bounds import majorant, radii, scale_range
from .casimir_profiles import powers
from .casimir_shells import check, constant, lower, spectrum, upper


def orient(blocks, signs):
    a, b = blocks
    return (
        a,
        replace(b, terms=tuple((*q, c * s) for (*q, c), s in zip(b.terms, signs, strict=True))),
    )


@lru_cache(maxsize=64)
def sums(r, t, h, stop):
    """Constant and nonconstant l1 norms of powers of the two positive waves."""
    vals = []
    co = {(0, 0): Q(1)}
    for _ in range(stop):
        tmp = defaultdict(Q)
        for (i, j), v in co.items():
            for e in (-1, 1):
                tmp[i + e, j] += v / (2 * r)
                tmp[i, j + e] += v / (2 * t)
        co = tmp
        a = 5 * co.get((0, 0), Q(0))
        b = 5 * sum((v for (i, j), v in co.items() if (i or j) and (i + h * j) % 5 == 0), Q(0))
        vals.append((a, b))
    return tuple(vals)


def residual(blocks, cut, x, stop):
    a, b = blocks
    (r, _, _, _, _), (_, t, _, _, _) = b.terms
    n = a.group.order + 5
    # At zero active angles the active radii are fixed. The extra phases
    # are the variables. Bound every term containing a nonconstant factor.
    opts = []
    for k, (u, *_) in enumerate(powers(a, stop), 1):
        if u:
            opts.append((2 * k, k, abs(u), Q(0)))
    for k, (u, v) in enumerate(sums(r, t, b.group.k, stop), 1):
        amp = b.amplitude(x).hi ** k
        if u or v:
            opts.append((k, k, amp * u, amp * v))
    layer = {(0, ()): (Q(1), Q(0))}
    result = defaultdict(Q)
    j = 0
    while layer:
        j += 1
        nxt = {}
        for (d, parts), (u, v) in layer.items():
            for w, k, c, s in opts:
                if w + d > stop:
                    continue
                key = (w + d, tuple(sorted((*parts, k))))
                y, z = nxt.get(key, (Q(0), Q(0)))
                nxt[key] = (y + u * c / j, z + (u * s + v * (c + s)) / j)
        for (d, parts), (_, v) in nxt.items():
            if v and d > 3:
                result[d] += constant(n, cut, parts).absolute().hi * d * d * v
        layer = nxt
    return result


def classify(blocks, x, cut, depth):
    a, b = blocks
    n = a.group.order + 5
    (r, _, _, _, _), (_, t, _, _, _) = b.terms
    h = b.group.k
    check(b.group.record() == [5, 1, h] and h in (2, 3))
    stop = 3 + depth
    # Cosines with phases 2D +/- E and D -/+ 2E have orthogonal
    # coefficient vectors of squared length five.
    co = constant(n, cut, (3,))
    left = b.amplitude(x).lo
    lead = lower(co.absolute().lo * 15 * left**3 / (4 * r * t * max(r, t)))
    lam = scale_range(x).hi
    vals = residual(blocks, cut, x, stop)
    finite = upper(sum((c * lam ** (d - 3) for d, c in vals.items()), Q(0)))
    base, tail = spectrum(n, cut)
    rows = radii(blocks, n, lam)
    outer = majorant(rows, Q(1), 3)
    inner = majorant(rows, Q(1), stop + 1)
    err1 = upper(base.hi * Q(inner["bound"]) * lam ** (stop - 2))
    err2 = upper(tail * Q(outer["bound"]))
    error = finite + err1 + err2
    e = 1 if h == 2 else -1
    return {
        "basis": [[2, -e], [1, 2 * e]],
        "amplitude": str(left),
        "coefficient": co.record(),
        "leading": str(lead),
        "remaining": {str(d): str(upper(v)) for d, v in sorted(vals.items())},
        "finite": str(finite),
        "inner": inner,
        "outer": outer,
        "taylor_error": str(err1),
        "lattice_error": str(err2),
        "error": str(error),
        "complete": error < 5 * lead,
    }
