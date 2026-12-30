"""Primitive Taylor coefficients at a cube. Exact low shells and a dimension induction."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

from .casimir_shells import (
    check,
    constant,
    relative,
    rising,
    shells,
    spectrum,
    stirling,
    upper,
)
from .evolve_model import point, root
from .vacuum_series import Box

GRID = 10**6
E = Q(2719, 1000)
UNIFORM = Box(Q(1, 16), Q(31, 16))


def up_root(v):
    """Millionths, deliberately including an extra unit at perfect squares."""
    return Q(isqrt(v.numerator * GRID**2 // v.denominator) + 1, GRID)


def wall_sq(n):
    """Upper bound on max(B_2,B_n)^2 for orders 2 through n."""
    return max(E**4 / 64, E ** (n + 4) * (factorial(n - 1) * Q(2, n + 4) ** n) ** 2 / 4)


def part(n, m, d, u):
    """Normalized mth coefficient of (u-d+d exp(2z))^(-s), after removing u^(-s)."""
    return Q(
        sum(
            (-1) ** (m - j) * a * rising(n, j) * d**j * (2 * u) ** (m - j)
            for j, a in enumerate(stirling(m))
        ),
        ((n + 4) * u) ** m,
    )


def low(n, m):
    """Two subsequent shells, bounding u^(-s) by u^(-floor(s))."""
    s = (n + 4) // 2
    a = 2 * n * part(n, m, 1, 2) - 1
    b = 2 * n * (n - 1) * part(n, m, 1, 3) - 2 * n * part(n, m, 2, 3) + Q(4, 3)
    return a / 2**s, b / 3**s


def gaussian(n, cut):
    """For cut >= n/2. The constant 18 also covers the reflected theta factor."""
    check(2 * cut >= n > 0)
    return Q(18, n) ** n * Q(n + 4, 4 * cut**2) ** 2


def short(n):
    """One dimension in the finite reduction of the infinite theorem."""
    check(2 <= n <= 24)
    stop = 3 if n <= 15 else 1
    head = []
    if stop == 3:
        for m in range(2, n + 1):
            a, b = low(n, m)
            check(abs(a) <= Q(1, 8) and abs(b) <= Q(1, 50))
            head.append([m, str(a), str(b)])
    count = shells(n, 24)
    terms = [up_root(Q(count[u] ** 2, u ** (n + 4))) for u in range(stop + 1, 25)]
    tail = up_root(gaussian(n, 24))
    mass = sum(terms) + tail
    error = up_root(wall_sq(n) * mass**2)
    limit = Q(3, 4) if n <= 15 else Q(1, 2) if n == 24 else Q(15, 16)
    check(error < limit)
    return {
        "n": n,
        "head": head,
        "stop": stop,
        "counts": list(count[1:]),
        "terms": list(map(str, terms)),
        "tail": str(tail),
        "mass": str(mass),
        "wall_sq": str(wall_sq(n)),
        "error": str(error),
        "limit": str(limit),
    }


def theorem():
    rows = [short(n) for n in range(2, 25)]
    q = Q(61, 50)
    h = Q(77, 100)
    g = gaussian(25, Q(25, 2))
    check(wall_sq(25) < 49 and 49 * g <= Q(3, 500) ** 2)
    check(q * h / 2 + Q(3, 500) < Q(1, 2))
    check(Q(1, 8) + Q(1, 50) + Q(3, 4) < Q(15, 16))
    return {
        "finite": rows,
        "growth": str(q),
        "marked": str(h),
        "high_sq": str(g),
        "next": str(q * h / 2 + Q(3, 500)),
        "ratio": UNIFORM.record(),
    }


def cauchy(n, m):
    """Radius R, and upper bounds for exp(2s R) and relative error per unit mass."""
    x = min(Q(m), Q(n + 4, 2))
    e = upper(root(E ** int(2 * x)).hi)
    return x / (n + 4), e, upper(e * factorial(m - 1) / (2 * x**m))


def quotient(a, b):
    check(0 < b.lo)
    return relative(a * Box(1 / b.hi, 1 / b.lo))


def intersect(a, b):
    return Box(max(a.lo, b.lo), min(a.hi, b.hi))


def leading(n, m):
    return Q(2 * (-(n + 4)) ** m, factorial(m))


@lru_cache(maxsize=256)
def coefficient(n, m):
    """[p_m] of C(tv)/C(0), including the volume factor. The linear term is exact."""
    check(type(n) is type(m) is int and 1 <= m <= n <= 128)
    out = {"n": n, "m": m, "sign": (-1) ** m}
    if m == 1:
        return out | {"response": point(Q(-4, n)).record(), "method": "scale"}
    center = leading(n, m)
    base, remote = spectrum(n, 192)
    mass = Box(base.lo, base.hi + remote)
    _, _, price = cauchy(n, m)
    if n <= 32 and m <= 15:
        # More precision than the universal theorem, for small probes.
        finite = constant(n, 192, (m,)).scale(1 / center)
        rest = remote
        method = "shells"
    else:
        finite = point(Q(1))
        rest = mass.hi - 2 * n
        method = "first"
    error = upper(price * rest)
    ratio = relative(finite + Box(-error, error))
    ratio = intersect(ratio, UNIFORM)
    response = quotient(ratio.scale(center), mass)
    check(response.lo * response.hi > 0)
    return out | {
        "method": method,
        "center": str(center),
        "mass": mass.record(),
        "finite": relative(finite).record(),
        "unresolved": str(rest),
        "price": str(price),
        "error": str(error),
        "ratio": ratio.record(),
        "response": response.record(),
    }
