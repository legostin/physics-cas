"""Infer a quadratic master potential from ladder and cross-background symmetries."""

from functools import lru_cache

import sympy as sp

from .duality_maps import check, show, x

t, s, B, r, q, lam, mu = sp.symbols("t s B r q lam mu")
c, h, g, b, d = sp.symbols("c h g b d")
L, N, z, u, n = sp.symbols("L N z u n")
A = sp.Symbol("A")


def speed(charge, shift):
    return x**2 - 2 * x**3 + charge * x**4 - shift


def factor(charge, level, branch, coef):
    return level - branch * x + coef * charge * x**2


def dispersion(charge, level, branch):
    return branch * (branch - h) - g * charge * (level - b)


def linear(expr, var):
    p = sp.Poly(sp.cancel(expr).as_numer_denom()[0], var)
    check(p.degree() == 1)
    return sp.factor(-p.nth(0) / p.nth(1))


def at(expr, subs):
    return sp.factor(sp.cancel(expr.subs(subs, simultaneous=True)))


@lru_cache(maxsize=1)
def geometry():
    # Non-identity branch. Compare the linear, quadratic, cubic, quartic
    # and constant coefficients, removing the known nonzero slope factors.
    raw = sp.Poly(speed(r, mu).subs(x, B + s * x) - s**2 * t * speed(q, lam), x)
    right = linear(raw.nth(1), r)
    offset = linear(raw.nth(2).subs(r, right), B)
    rr = at(right, {B: offset})
    slope = linear(raw.nth(3).subs({r: rr, B: offset}) / s**2, s)
    solution = {r: rr, B: offset, s: slope}
    solution[q] = linear(at(raw.nth(4), solution), q)
    solution[mu] = linear(at(raw.nth(0), solution), mu)
    check(all(at(v, solution) == 0 for v in raw.all_coeffs()))
    return solution


def transport():
    """Eliminate the two potential identities before imposing either eigenvalue law."""
    geo = geometry()
    raw = sp.Poly(factor(r, N, z, c).subs(x, B + s * x) - t * factor(q, L, A, c), x)
    check(at(raw.nth(2), geo) == 0)
    target = linear(at(raw.nth(0), geo), z)
    source = linear(at(raw.nth(1), geo), A)
    # Difference of the two eigenvalue conditions modulo the target law.
    residual = at(dispersion(q, L, A), {q: geo[q], A: source, L: linear(at(raw.nth(0), geo), L)})
    residual = sp.factor(residual - (geo[s] / t) ** 2 * dispersion(geo[r], N, z))
    return target, source, residual


@lru_cache(maxsize=1)
def recover():
    geo = geometry()
    target, source, residual = transport()
    # Unknown integer shift on a fixed pair of backgrounds. The fourth
    # coefficient is a square, so every infinite ladder forces t=1.
    pair = dispersion(geo[r], N, target)
    angular = at(pair, {N: n * (n + 1), L: (n + d) * (n + d + 1)})
    fourth = sp.Poly(angular, n).nth(4)
    check(sp.Poly(fourth.as_numer_denom()[0], t).sqf_part().monic().as_expr() == t - 1)
    check(sp.Poly(angular, n).degree() == 4)
    # Vanishing on five consecutive levels annihilates the fourth difference.
    finite = sp.factor(
        sum((-1) ** j * sp.binomial(4, j) * angular.subs(n, n + j) for j in range(5))
    )
    check(sp.cancel(finite - 24 * fourth) == 0)
    ladder = sp.Poly(angular.subs(t, 1), n).all_coeffs()
    # The first two coefficients also determine g and h. After substitution,
    # a single off-ladder solution with t != 1 suffices.
    gg = linear(ladder[0], g)
    hh = linear(ladder[1].subs(g, gg), h)
    cross = sp.factor(residual.subs({g: gg, h: hh}))
    extra = sp.factor(cross / (t**2 - 1) * (2 * t + 1) ** 2)
    check(extra.free_symbols <= {d, c, b})
    inv = sp.Symbol("inv")
    basis = sp.groebner([*ladder, extra, d * inv - 1], inv, g, h, c, d, b, domain=sp.QQ)
    eliminated = [p.as_expr() for p in basis.polys if not p.as_expr().has(inv)]
    (relation,) = [p for p in eliminated if p.free_symbols <= {b, d}]
    quotient = sp.factor(linear(relation.subs(d**2, u), u))
    numerator, denominator = sp.fraction(quotient)
    # For integer b,d the denominator must divide the constant remainder.
    quotient_part, rem = sp.div(numerator, denominator, b)
    multiplier = sp.ilcm(*[v.q for v in sp.Poly(quotient_part, b).all_coeffs()], rem.q)
    remainder = int(multiplier * rem)
    check(remainder != 0)
    trials = []
    for k in sp.divisors(abs(remainder)):
        value = linear(denominator - k, b)
        if not value.is_Integer or value < 0:
            continue
        dd = sp.sqrt(quotient.subs(b, value))
        if not dd.is_Integer or dd <= 0:
            continue
        sol = {b: value, d: dd}
        for var in (c, h, g):
            (eq,) = [p for p in eliminated if p.has(var)]
            sol[var] = linear(eq.subs(sol), var)
        check(all(p.subs(sol) == 0 for p in [*ladder, extra]))
        trials.append(
            ({str(k): int(v) for k, v in sol.items()}, sol[h] > 0 and sol[c] > 0 and sol[g] > 0)
        )
    (chosen,) = [item for item, ok in trials if ok]
    selected = {k: chosen[str(k)] for k in (c, h, g, b)}
    polynomial = sp.factor(pair.subs(selected) * geo[B] ** 2)
    check(sp.factor(residual.subs(selected)) == 0)
    return (
        {
            "geometry": {str(k): show(v) for k, v in geo.items()},
            "target": show(target),
            "source": show(source),
            "fourth": show(fourth),
            "fourth_difference": show(finite),
            "ladder": list(map(show, ladder)),
            "residual": show(residual),
            "alternate": show(cross),
            "basis": [str(p) for p in eliminated],
            "shift_squared": show(quotient),
            "integer_division": [
                str(multiplier),
                str(sp.expand(multiplier * quotient_part)),
                str(remainder),
            ],
            "candidates": [sol for sol, _ in trials],
            "selected": chosen,
            "pairs": str(sp.collect(sp.expand(polynomial), t)),
        },
        polynomial,
        target.subs(selected),
        source.subs(selected),
    )
