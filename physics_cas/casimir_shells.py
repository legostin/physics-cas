"""Exact finite Epstein shells, with a separate majorant for all higher momenta.

Here T(q) = sum q^(j²). A shell is a coefficient of T(q)^n.
The only rounding before the angular calculation is outward to rational grids.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial, floor, isqrt, prod

from .evolve_model import outward, point, root
from .mixing_cover import TAU_HI, TAU_LO
from .vacuum_series import Box

GRID = 10**32
PI = Box(TAU_LO / 2, TAU_HI / 2)


def check(ok, message="Проверьте спектр и границы расчёта Казимира"):
    if not ok:
        raise ValueError(message)


def upper(x, grid=GRID):
    return Q(ceil(x * grid), grid)


def lower(x, grid=GRID):
    return Q(floor(x * grid), grid)


def relative(v):
    # Preserve the sign even for very light modes or a very small M/H.
    def end(q, func):
        if not q:
            return Q(0)
        k = max(0, q.denominator.bit_length() - q.numerator.bit_length() + 1)
        return func(q, GRID * (1 << k))

    return Box(end(v.lo, lower), end(v.hi, upper))


@lru_cache(maxsize=64)
def shells(n, cut):
    a = [1] + [0] * cut
    for _ in range(n):
        b = a.copy()
        for i in range(1, isqrt(cut) + 1):
            for j in range(i * i, cut + 1):
                b[j] += 2 * a[j - i * i]
        a = b
    return tuple(a)


@lru_cache(maxsize=8)
def logarithm(cut):
    """Integral coefficients of D log T = (D T)/T, D=q d/dq."""
    b = [0]
    for m in range(1, cut + 1):
        r = isqrt(m)
        b.append((2 * m if r * r == m else 0) - 2 * sum(b[m - j * j] for j in range(1, r + 1)))
    return tuple(b)


@lru_cache(maxsize=128)
def stirling(k):
    v = [1]
    for _ in range(k):
        v = [0] + [v[j - 1] + j * v[j] for j in range(1, len(v))] + [v[-1]]
    return tuple(v)


@lru_cache(maxsize=128)
def insert(k, cut):
    """Polynomial in proper time for (k!/2^k) times the kth radial coefficient."""
    b = logarithm(cut)
    return tuple(
        (j, tuple((-1) ** j * c * b[m] * m ** (j - 1) for m in range(cut + 1)))
        for j, c in enumerate(stirling(k))
        if c
    )


def convolution(a, b):
    """First coefficients of two integral polynomials, truncated after degree cut."""
    return tuple(
        sum(u * v for u, v in zip(a[:m], b[m - 1 :: -1], strict=True)) for m in range(1, len(a) + 1)
    )


@lru_cache(maxsize=384)
def polynomial(n, cut, parts):
    if not parts:
        return ((0, shells(n, cut)),)
    out = {}
    for j, a in polynomial(n, cut, parts[:-1]):
        for k, b in insert(parts[-1], cut):
            row = out.setdefault(j + k, [0] * (cut + 1))
            for m, x in enumerate(convolution(a, b)):
                row[m] += x
    return tuple((k, tuple(v)) for k, v in sorted(out.items()))


@lru_cache(maxsize=64)
def norm(n, cut):
    # m is the squared norm. Nonsquare m at odd n gives one square root.
    out = [point(Q(0))]
    for m in range(1, cut + 1):
        q = Q(1, m ** ((n + 4) // 2))
        z = root(Q(1, m), 40) if n % 2 else point(Q(1))
        out.append(z.scale(q))
    return tuple(out)


@lru_cache(maxsize=256)
def rising(n, k):
    return prod(n + 4 + 2 * j for j in range(k))


@lru_cache(maxsize=512)
def constant(n, cut, parts):
    """Mellin integral of a product of log-theta coefficients times T^n.

    The finite coefficient of q^m is a polynomial times exp(-m t).
    Its monomial t^j integrates to Gamma(s+j)/m^(s+j), s=(n+4)/2.
    Exclude m=0. No assumption of independence of the radii is needed.
    """
    order = sum(parts)
    rows = polynomial(n, cut, parts)
    weights = norm(n, cut)
    f = prod(factorial(k) for k in parts)
    a = b = 0
    for m in range(1, cut + 1):
        c = sum(v[m] * rising(n, j) * (2 * m) ** (order - j) for j, v in rows)
        if c:
            z = weights[m].scale(Q(c, f * m**order) * GRID)
            a += floor(z.lo)
            b += ceil(z.hi)
    return Box(Q(a, GRID), Q(b, GRID))


@lru_cache(maxsize=64)
def tail(n, cut):
    """Counting inside balls with a Gaussian, then integrating the count.

    For T² >= cut >= n, choose a=n/(2T²). The reflected theta correction
    is at most 2/(exp(18)-1) < 10^-6. Then N(T) <= (2πe/n)^(n/2)
    (1+10^-6)^n T^n. Integrate (n+4) N(T) T^(-n-5) above sqrt(cut).
    """
    check(n > 0 and cut >= n)
    base = 2 * PI.hi * Q("2.718282") / n
    c = base ** (n // 2) * (root(base).hi if n % 2 else 1)
    return upper(c * Q("1.000001") ** n * Q(n + 4, 4 * cut**2))


@lru_cache(maxsize=64)
def spectrum(n, cut):
    finite = constant(n, cut, ())
    return finite, tail(n, cut)


def prefactor(n):
    """Gamma(2+n/2)/(32 π^(4+2+n/2)), one real periodic scalar."""
    s = (n + 4) // 2
    # sqrt(pi) cancels between the gamma function and pi^(s+1/2).
    c = Q(prod(range(1, 2 * s, 2)), 2**s) if n % 2 else Q(factorial(s - 1))
    c /= 32
    return outward(Box(c / PI.hi ** (s + 4), c / PI.lo ** (s + 4)), GRID)
