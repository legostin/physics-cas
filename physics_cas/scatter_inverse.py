"""Finite inverse scattering for real equal-delay stacks, with exact phase alternatives."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod

import sympy as sp

from .drive_models import check
from .two_circles import interpolate, recover_shape

x, u = sp.symbols("x u")


def strings(row):
    return list(map(str, row))


def impedance(left, interfaces):
    result = [left]
    for r in interfaces:
        result.append(result[-1] * (1 - r) / (1 + r))
    return tuple(result)


def stack(interfaces):
    """Reflection pair in ascending powers of the round-trip delay."""
    n, d = (interfaces[-1],), (Q(1),)
    for r in reversed(interfaces[:-1]):
        tail, head = (Q(0), *n), (*d, Q(0))
        n = tuple(a + r * b for a, b in zip(tail, head, strict=True))
        d = tuple(r * a + b for a, b in zip(tail, head, strict=True))
    return n, d


def peel(n, d):
    """Recover each real interface in turn and reject any non-passive branch."""
    interfaces = []
    while n:
        r = n[0]
        if abs(r) >= 1 or d[0] != 1 or (len(n) > 1 and d[-1] != r * n[-1]):
            return None
        interfaces.append(r)
        scale = 1 - r * r
        n, d = (
            tuple((a - r * b) / scale for a, b in zip(n[1:], d[1:], strict=True)),
            tuple((b - r * a) / scale for a, b in zip(n[:-1], d[:-1], strict=True)),
        )
    return tuple(interfaces)


def stable(d):
    """Schur reduction of D, whose constant term is one. Require roots outside."""
    while len(d) > 1:
        r = d[-1]
        if abs(r) >= 1:
            return False
        d = tuple((a - r * b) / (1 - r * r) for a, b in zip(d[:-1], reversed(d[1:]), strict=True))
    return d == (Q(1),)


def coeffs(f):
    return tuple(map(Q, reversed(f.all_coeffs())))


def reciprocal(f):
    return sp.Poly.from_list(f.all_coeffs()[::-1], gens=u, domain=sp.QQ).monic()


def lift(f, n):
    return sp.Poly(sp.cancel(u**n * f.subs(x, (u + 1 / u) / 2)), u, domain=sp.QQ)


def factors(poly):
    """Enumerate F(0)=1 with F(u)u^n F(1/u) proportional to poly.

    Over Q, irreducible reciprocal pairs can exchange any integer multiplicity.
    Real completeness is asserted only for linear or nonreal quadratic blocks.
    """
    one = sp.Poly(1, u, domain=sp.QQ)
    blocks = {f.monic(): int(m) for f, m in poly.factor_list()[1]}
    split = all(f.degree() == 1 or (f.degree() == 2 and f.discriminant() < 0) for f in blocks)
    options = []
    catalog = []
    for f in sorted(blocks, key=coeffs):
        if f not in blocks:
            continue
        g = reciprocal(f)
        count = blocks.pop(f)
        catalog.append(
            {"factor": strings(coeffs(f)), "reverse": strings(coeffs(g)), "count": count}
        )
        if f == g:
            options.append([f ** (count // 2)] if count % 2 == 0 else [])
        else:
            check(blocks.pop(g) == count)
            options.append([f**k * g ** (count - k) for k in range(count + 1)])
    results = []
    for choice in product(*options):
        h = prod(choice, start=one)
        results.append(tuple(v / Q(h.TC()) for v in coeffs(h)))
    return sorted(results), catalog, split


def square_root(v):
    if v < 0:
        return None
    s = Q(isqrt(v.numerator), isqrt(v.denominator))
    return s if s * s == v else None


def recover(p):
    """The bound is on the reduced degree, with matched exterior pads removed."""
    values = {a: 1 / (1 - b) for a, b in p.training.items()}
    if p.right is not None:
        static = (p.left - p.right) / (p.left + p.right)
        val = 1 / (1 - static**2)
        if Q(1) in values and values[Q(1)] != val:
            return {"status": "inconsistent", "reason": "endpoint"}, {}
        values[Q(1)] = val
    ordered = sorted(values.items())
    check(len(values) > p.order, "Недостаточно разных значений косинуса для заданного порядка")
    J = interpolate(ordered[: p.order + 1], x)
    n = int(J.degree())
    info = {
        "order": n,
        "inverse_transmission": strings(coeffs(J)),
        "nodes": {str(a): str(b) for a, b in ordered},
    }
    if any(J.eval(a) != v for a, v in ordered):
        return info | {"status": "inconsistent", "reason": "interpolation"}, {}
    if p.sweep is None:
        return enumerate_profiles(p, J, info)
    return radial(p, J, info)


def radial(p, J, info):
    n = info["order"]
    s, records = p.sweep
    info.update(radius=str(s), method="two_circles")
    if n == 0:
        if any(a != J.TC() - 1 or b != J.TC() for a, b in records.values()):
            return info | {"status": "inconsistent", "reason": "constant"}, {}
        return enumerate_profiles(p, J, info)
    check(len(records) >= n, "Во втором спектре нужно хотя бы n разных косинусов")
    shots = [{x: s**n * v[j] for x, v in records.items()} for j in (0, 1)]
    solutions = [recover_shape(J - 1 + j, shots[j], s) for j in (0, 1)]
    if None in solutions:
        return info | {"status": "inconsistent", "reason": "rank_one"}, {}
    (c, v), (d0, d) = solutions
    tau = 1 / d0
    if tau > 1 or not stable(d):
        return info | {"status": "inconsistent", "reason": "passivity"}, {}
    scale = square_root(c * tau)
    info.update(
        denominator=strings(d),
        throughput=str(tau),
        numerator_shape=strings(v),
        numerator_scale_squared=str(c * tau),
    )
    if scale is None:
        return info | {"status": "unresolved", "reason": "irrational_scale"}, {}
    numerators = [tuple(sign * scale * h for h in v) for sign in (-1, 1)]
    return validate(p, J, info, numerators, d, tau, True)


def enumerate_profiles(p, J, info):
    n = info["order"]
    D = lift(J.as_expr(), n)
    candidates, proof, _ = factors(D)
    info["denominator_factors"] = proof
    good = [d for d in candidates if stable(d)]
    if not good:
        return info | {"status": "unresolved", "reason": "no_stable_rational_denominator"}, {}
    check(len(good) == 1)
    d = good[0]
    tau = d[-1] / Q(D.LC())
    if not 0 < tau <= 1:
        return info | {"status": "inconsistent", "reason": "throughput"}, {}
    info.update(denominator=strings(d), throughput=str(tau))
    N = lift(J.as_expr() - 1, n)
    if N.is_zero:
        numerators = [(Q(0),)]
        blocks = []
        complete = True
    else:
        shapes, blocks, complete = factors(N)
        numerators = []
        for shape in shapes:
            s = square_root(tau * Q(N.LC()) / shape[-1])
            if s is None:
                complete = False
                continue
            for sign in (1, -1):
                numerators.append(tuple(sign * s * v for v in shape))
    info.update(numerator_factors=blocks, real_complete=complete)
    return validate(p, J, info, numerators, d, tau, complete)


def validate(p, J, info, numerators, d, tau, complete):
    info["real_complete"] = complete
    n = info["order"]
    D = lift(J.as_expr(), n)
    N = lift(J.as_expr() - 1, n)
    models = {}
    for num in sorted(numerators):
        r = peel(num, d)
        if r is None:
            continue
        media = impedance(p.left, r)
        if p.right is not None and media[-1] != p.right:
            continue
        check(stack(r) == (num, d) and prod(1 - v * v for v in r) == tau)
        # Verify the whole power polynomial, not just the interpolation nodes.
        check(
            sp.Poly.from_list(list(reversed(num)), gens=u, domain=sp.QQ)
            * sp.Poly.from_list(list(num), gens=u, domain=sp.QQ)
            == N.mul_ground(tau)
        )
        check(
            sp.Poly.from_list(list(reversed(d)), gens=u, domain=sp.QQ)
            * sp.Poly.from_list(list(d), gens=u, domain=sp.QQ)
            == D.mul_ground(tau)
        )
        models[f"m{len(models):02}"] = r
    if not models:
        return info | {
            "status": "inconsistent" if complete else "unresolved",
            "reason": "no_profile",
        }, {}
    return info | {"status": "real_complete" if complete else "rational_only"}, models
