"""Recover a real polynomial from two Chebyshev power spectra without root selection."""

from fractions import Fraction as Q

import sympy as sp

from .drive_models import check


def interpolate(samples, x):
    """Newton interpolation over Q, deterministic even for a long delay train."""
    f = sp.Poly(0, x, domain=sp.QQ)
    basis = sp.Poly(1, x, domain=sp.QQ)
    for a, y in samples:
        f += basis.mul_ground((y - f.eval(a)) / basis.eval(a))
        basis *= sp.Poly(x - a, x, domain=sp.QQ)
    return f


def lags(f, n, s):
    """j counts inwards from the longest lag. Remove its common s^(n-j)."""
    x = f.gens[0]
    out = []
    for k in range(n, -1, -1):
        T = sp.Poly(sp.chebyshevt(k, x), x, domain=sp.QQ)
        c = f.nth(k) / T.LC()
        f -= T.mul_ground(c)
        out.append(Q(c) / (s**k * (2 if k else 1)))
    check(f.is_zero)
    return out


def recover_shape(outer, values, s):
    """Return (squared constant coefficient, coefficients divided by constant).

    Require nonzero endpoint coefficients. Data include n+1 outer samples
    (already interpolated) and at least n inner samples for degree n>0.
    """
    n = int(outer.degree())
    x = outer.gens[0]
    check(n >= 1 and 0 < s < 1 and len(values) >= n)
    # The coefficient of x^n is fixed by the first sweep, even at radius s.
    lead = outer.LC() * s**n
    inner = interpolate([(a, b - lead * a**n) for a, b in sorted(values.items())[:n]], x)
    inner += sp.Poly(lead * x**n, x, domain=sp.QQ)
    if any(inner.eval(a) != b for a, b in values.items()):
        return None
    u, v = lags(outer, n, Q(1)), lags(inner, n, s)
    check(u[0] == v[0] and u[0])
    # A[j]=c_0 c_(n-j), B[j]=c_j c_n. All interior products are now known.
    A, B = [u[0]], [u[0]]
    t = s * s
    for j in range(1, n + 1):
        a, b = u[j], v[j]
        for i in range(1, j):
            known = B[i] * A[j - i] / u[0]
            a -= known
            b -= known * t**i
        h = (a - b) / (1 - t**j)
        B.append(h)
        A.append(a - h)
    if A[-1] <= 0:
        return None
    shape = tuple(v / A[-1] for v in reversed(A))
    # Arbitrary data may fail the rank-one condition even if every lag existed.
    if any(A[-1] * shape[i] * shape[-1] != B[i] for i in range(n + 1)):
        return None
    return A[-1], shape
