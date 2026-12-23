"""Complete one-parameter sign survey, including algebraic transition points."""

import sympy as sp

from .atlas_completion import omega
from .causality_symbol import check, strings
from .expressions import Expressions
from .uplift_system import number, vector

t = sp.Symbol("t", real=True)


def invariants(x, p, G, cap):
    """Characteristic coefficients without a choice of moving symplectic basis."""
    n = x.rows
    J = omega(n // 2)
    y = -J * p
    c = sp.cancel(x.dot(p))
    if c == 0:
        return [c], []
    fixed = (x * x.T + y * y.T) / c
    imag = J - (x * y.T - y * x.T) / c
    # A product similar to a Hermitian matrix whenever G is positive definite.
    pencil = ((fixed + sp.I * imag) * G - cap * sp.eye(n)).applyfunc(sp.cancel)
    energy = [c] + [sp.cancel(z) for z in (-G).charpoly().all_coeffs()[1:]]
    test = [sp.cancel(z) for z in pencil.charpoly().all_coeffs()[1:]]
    check(all(not z.has(sp.I) for z in test))
    return energy, test


def cuts(expressions):
    factors = sp.Poly(1, t, domain=sp.QQ)
    polys = []
    for f in expressions:
        a, b = sp.cancel(f).as_numer_denom()
        p = sp.Poly(a * b, t, domain=sp.QQ)
        check(p.degree() <= 256, "Слишком высокая степень вдоль пути")
        if not p.is_zero:
            factors = factors.lcm(p.sqf_part().monic())
        polys.append(p)
    return polys, factors


def segments(poly, lo, hi):
    eps = sp.Rational(1, 10**8)
    while True:
        boxes = poly.intervals(inf=lo, sup=hi, eps=eps)
        points = [(lo, lo)] + [(a, b) for (a, b), _ in boxes if a != b or lo < a < hi] + [(hi, hi)]
        if all(points[i][1] < points[i + 1][0] for i in range(len(points) - 1)):
            return points
        eps /= 2


def scan(xs, h, jets, spec, domain=()):
    check(
        isinstance(spec, dict)
        and {"state", "interval"} <= set(spec) <= {"state", "interval", "cap"}
    )
    lo, hi = vector(spec["interval"], 2)
    cap = number(spec.get("cap", "1"))
    check(lo < hi and cap > 0)
    parser = Expressions((t,))
    state = parser.vector(spec["state"], len(xs))
    at = dict(zip(xs, state, strict=True))
    p, G = (obj.xreplace(at).applyfunc(sp.cancel) for obj in jets)
    check(not any(f.has(sp.zoo, sp.nan) for f in (*p, *G, h.xreplace(at))))
    energy, test = invariants(sp.Matrix(state), p, G, cap)
    guards = [*parser.nonzero, h.as_numer_denom()[1].xreplace(at)]
    guards.extend(g.xreplace(at) for g in domain)
    guards.extend(sp.cancel(f).as_numer_denom()[1] for f in (*p, *G, *energy))
    # Denominators of the test also contain c, which is classified by energy first.
    polys, poly = cuts([*guards, sp.cancel(sum(v**2 for v in state)), *energy, *test])
    points = segments(poly, lo, hi)

    def classify(a, b):
        def sign(f):
            if f.is_zero or (a != b and f.count_roots(a, b)):
                return 0
            return int(sp.sign(f.eval(a)))

        signs = [sign(f) for f in polys]
        m = len(guards)
        if 0 in signs[:m]:
            return "pole"
        if signs[m] == 0:
            return "zero_field"
        m += 1
        if min(signs[m : m + len(energy)]) <= 0:
            return "energy_excluded"
        return "excluded" if -1 in signs[m + len(energy) :] else "feasible"

    bands = []
    for i, (_, right) in enumerate(points[:-1]):
        u = (right + points[i + 1][0]) / 2
        bands.append({"sample": str(u), "status": classify(u, u)})
    return {
        "cap": str(cap),
        "positive": strings(map(sp.factor, energy)),
        "nonnegative": strings(map(sp.factor, test)),
        "cuts": str(sp.factor(poly.as_expr())),
        "points": [{"at": strings([a, b]), "status": classify(a, b)} for a, b in points],
        "bands": bands,
    }
