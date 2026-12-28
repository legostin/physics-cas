"""Exact synthesis of two commuting real quadratic readouts from complex lines.

The overall scale is free. H is traceless and nonzero, G=t I+g H.
A normal mode may have zero amplitude. All computations use rational numbers
and, in a 3:1 collision, at most one positive real square root at a time.
"""

import sympy as sp

from .spectral_relations import check


def reduced(z):
    return sp.expand(sp.cancel(sp.expand_complex(z)))


def parts(z):
    a, b = reduced(z).as_real_imag()
    return sp.cancel(a), sp.cancel(b)


def real(z):
    a, b = parts(z)
    return a if not b else None


def nonnegative(x):
    known = x.is_nonnegative
    check(known is not None, "Не удалось установить знак радикала")
    return known


def coordinates(z):
    return list(map(str, parts(z)))


def solve(a, b, c, u, v, w, sign):
    """At a collision sign fixes the orientation of the fast squared phasor."""
    if not c and w:
        return None
    g = real(w / c) if c else sp.S.Zero
    if g is None:
        return None
    if a and b:
        first, last = real(u / a), real(v / b)
        if first is None or last is None:
            return None
        h = sp.Integer(-sign)
        g = (first + last) / 2
        if reduced(g * c - w):
            return None
        t = h * (first - last) / 2
        p, q = a / h, -b / h
        k2 = real(-(c**2) / (4 * a * b))
        if k2 is None or not nonnegative(k2):
            return None
        return p, q, h, k2, t, g
    if a or b:
        # h is nonzero, so the mode missing from X also vanishes in Y.
        if c or (v if a else u):
            return None
        factor = real(u / a if a else v / b)
        if factor is None:
            return None
        return a, -b, sp.S.One, sp.S.Zero, sp.S.Zero, factor
    if not c:
        if u and v:
            return None
        return u, v, sp.S.Zero, sp.S.One, sp.S.One, sp.S.Zero
    # Both oscillations are active and H is purely off diagonal.
    if u and v:
        t = sp.Integer(sign)
        k2 = real(c**2 / (4 * u * v))
        if k2 is not None and nonnegative(k2) and k2 != 0:
            return u / t, v / t, sp.S.Zero, k2, t, g
    if u or v:
        return None
    return sp.S.One, c**2 / 4, sp.S.Zero, sp.S.One, sp.S.Zero, g


def recover(values, merge):
    def read(z):
        return sp.Rational(z.re) + sp.I * sp.Rational(z.im)

    a, b, c, u, v, w = map(read, values)
    candidates = [(1, sp.S.Zero)]
    if merge and c:
        anchor = b or v
        if anchor:
            mag = sp.sqrt(sp.re(anchor) ** 2 + sp.im(anchor) ** 2)
            z = reduced(anchor * sp.conjugate(c) / mag)
            candidates = [(1, z), (-1, -z)]
        else:
            # h=t=0. With no fast double the difference line can have any phase.
            if reduced(a * sp.conjugate(a) - c * sp.conjugate(c)):
                return None
            candidates = [(1, a)]
    for sign, z in candidates:
        delta = reduced(z * w / c) if z else sp.S.Zero
        ans = solve(reduced(a - z), b, c, reduced(u - delta), v, w, sign)
        if not ans:
            continue
        p, q, h, k2, t, g = ans
        if z and not (b or v):
            p = reduced(sp.conjugate(z) / sp.conjugate(c))
            q = reduced(c**2 / (4 * p))
        # p,q are the squares of the complex mode amplitudes. The two choices
        # of one square root allow the required sign of the sum line.
        if z:
            check(not reduced(sp.conjugate(c) * q - z * sp.sqrt(sp.expand(q * sp.conjugate(q)))))
        check(
            all(
                not reduced(x)
                for x in (
                    a - z - h * p,
                    b + h * q,
                    c**2 - 4 * k2 * p * q,
                    u - delta - (t + g * h) * p,
                    v - (t - g * h) * q,
                    w - g * c,
                )
            )
        )
        check((h**2 + k2).is_positive is True)
        return {
            "slow_squared": coordinates(p),
            "fast_squared": coordinates(q),
            "diagonal": str(h),
            "mixed_squared": str(k2),
            "mixing_squared": str(sp.cancel(h**2 / (h**2 + k2))),
            "identity": str(t),
            "proportional": str(g),
            "overlap": coordinates(z),
        }
    return None
