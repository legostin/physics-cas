"""Uniform Taylor and lattice tails for directional curvatures."""

from fractions import Fraction as Q
from functools import lru_cache

from .casimir_profiles import ZERO, partitions, traces
from .casimir_shells import GRID, check, constant, prefactor, spectrum, upper
from .evolve_model import exp_box, outward, root
from .vacuum_series import Box

MAX_TRACE = 14
MAX_DEGREE = 20


def scale_range(x):
    return Box(root(x.lo).lo, root(x.hi).hi)


def exp_interval(y):
    def endpoint(a):
        z = exp_box(abs(a))
        if a >= 0:
            return z
        return Box(1 / z.hi, 1 / z.lo)

    check(y.absolute().hi <= 1)
    return outward(Box(endpoint(y.lo).lo, endpoint(y.hi).hi), GRID)


@lru_cache(maxsize=128)
def radii(blocks, n, scale):
    # For each nonzero winding, divide by its squared Euclidean norm.
    # The denominator is now a convex combination of exp(2*r_i).
    # In absolute Fourier-Taylor coefficients, its difference from 1
    # has norm at most exp(2*B)-1. Sum the absolute binomial series.
    rows = []
    for i in range(2, 46):
        r = Q(i, 100)
        if r < 4 * scale:
            continue
        b = upper(max(t.envelope(r) for t in blocks))
        if b > Q(1, 3):
            continue
        e = upper(exp_box(2 * b).hi)
        z = 1 / (2 - e)
        a = z ** ((n + 4) // 2)
        if n % 2:
            a *= root(z).hi
        rows.append((r, b, e, upper(a)))
    check(rows, "Не удалось ограничить биномиальный ряд")
    return tuple(rows)


def majorant(rows, speed, k):
    # At Taylor degree j every angular frequency is <= speed*j.
    # For lambda<=R/4, j^2 (lambda/R)^(j-k) <= k^2 for j>=k>=1.
    z, r, b, e, a = min((upper((speed * k) ** 2 * a / r**k), r, b, e, a) for r, b, e, a in rows)
    return {
        "order": k,
        "radius": str(r),
        "envelope": str(b),
        "exponential": str(e),
        "series": str(a),
        "bound": str(z),
    }


def volume(val, x):
    z = ZERO
    for (d, k), v in val.items():
        if k == 1:
            z += v * scale_range(x).power(d)
    return exp_interval(z)


def direction(blocks, x, cut, depth, vector):
    n = sum(b.group.order for b in blocks)
    scale = scale_range(x)
    table = traces(blocks, x, vector, MAX_DEGREE)
    val, curv, witness = table
    d = min(witness[0][0], MAX_TRACE + 1) if witness else MAX_TRACE + 1
    stop = min(d + depth, MAX_DEGREE)
    seen = [
        {"block": i, "power": k, "weight": h, "second": str(q)}
        for h, i, k, q in witness
        if h <= stop
    ]
    terms = partitions(
        {key: c for key, c in val.items() if key[0] <= stop - d},
        {key: c for key, c in curv.items() if key[0] <= stop},
        stop,
    )
    co = {k: ZERO for k in range(d, stop + 1)}
    for (k, p), v in sorted(terms.items()):
        co[k] += v * constant(n, cut, p)
    co = {k: outward(v, GRID) for k, v in co.items()}
    nominal = ZERO
    for k, v in co.items():
        nominal += v * scale.power(k - d)
    nominal = outward(nominal, GRID)
    low, high = spectrum(n, cut)
    speed = max(t.speed(vector) for t in blocks)
    rows = radii(blocks, n, scale.hi)
    outer = majorant(rows, speed, d)
    inner = majorant(rows, speed, stop + 1)
    infinite = upper(high * Q(outer["bound"]))
    analytic = upper(low.hi * Q(inner["bound"]) * scale.hi ** (stop + 1 - d))
    error = infinite + analytic
    full = nominal + Box(-error, error)
    mult = volume(val, x) * prefactor(n)
    out = outward((full * mult).scale(-1), GRID)
    return {
        "direction": list(vector),
        "order": d,
        "last": stop,
        "traces": seen,
        "parts": len(terms),
        "coefficients": {str(k): v.record() for k, v in co.items()},
        "partial": nominal.record(),
        "speed": str(speed),
        "outer": outer,
        "inner": inner,
        "lattice_error": str(infinite),
        "taylor_error": str(analytic),
        "unscaled": full.record(),
        "curvature": out.record(),
    }


def unpack(row):
    return Box(*map(Q, row))


def matrix(entries, scale):
    # Simultaneously bracket UU, UV, VV and both diagonal directions.
    # A common power of lambda is factored out before testing the determinant.
    d = min(e["order"] for e in entries)
    a, c, p, m = [unpack(e["curvature"]) * scale.power(e["order"] - d) for e in entries]
    b = (p - m).scale(Q(1, 4))
    det1 = a * c - b.absolute().power(2)
    det2 = (p * m - (a - c).absolute().power(2)).scale(Q(1, 4))
    det = outward(Box(max(det1.lo, det2.lo), min(det1.hi, det2.hi)), GRID)
    if det.lo > 0:
        # The second determinant bound may be the tighter one, even if
        # the interval for the first diagonal crosses zero.
        status = "minimum" if any(y.lo > 0 for y in (a, c, p, m)) else "maximum"
        check(status == "minimum" or any(y.hi < 0 for y in (a, c, p, m)))
    elif det.hi < 0 or (
        any(Q(e["curvature"][1]) < 0 for e in entries)
        and any(Q(e["curvature"][0]) > 0 for e in entries)
    ):
        status = "saddle"
    elif any(Q(e["curvature"][1]) < 0 for e in entries):
        status = "negative"
    else:
        status = "open"
    return {
        "order": d,
        "entries": [outward(v, GRID).record() for v in (a, b, c)],
        "determinant": det.record(),
        "status": status,
    }


AXES = ((1, 0), (0, 1), (1, 1), (1, -1))


def enclose(blocks, x, cut, depth):
    n = sum(b.group.order for b in blocks)
    check(1 <= n <= 64 and type(cut) is int and max(n, 16) <= cut <= 192)
    check(type(depth) is int and 0 <= depth <= 6)
    check(0 <= x.lo <= x.hi <= Q(1, 400) and x.hi > 0)
    # The corner is stationary by simultaneous inversion. A constant profile
    # for each copy of a group must cancel out of the angle derivatives.
    entries = [direction(blocks, x, cut, depth, v) for v in AXES]
    low, high = spectrum(n, cut)
    vol = volume(traces(blocks, x, (1, 0), MAX_DEGREE)[0], x)
    return {
        "dimension": n,
        "volume": vol.record(),
        "prefactor": prefactor(n).record(),
        "finite": low.record(),
        "tail": str(high),
        "directions": entries,
        "matrix": matrix(entries, scale_range(x)),
    }
