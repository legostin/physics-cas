"""Lift a completed transverse block back to component wave equations."""

import sympy as sp

from .atlas_completion import bound
from .causality_cone import reduce_axes
from .causality_symbol import System, check, inertia, negative, strings, v
from .causality_ward import aligned, trial
from .uplift_system import encode, number, vector


def response(G, A):
    """Inverse electric Legendre transform. Magnetic order is 12,13,23."""
    m = G.rows // 2
    n = 3 * m
    energy = sp.zeros(2 * n)
    for k, block in enumerate((G, A, A)):
        ix = [3 * i + k for i in range(m)] + [n + 3 * i + 2 - k for i in range(m)]
        signs = [1] * m + ([-1 if k == 1 else 1] * m)
        for i, a in enumerate(ix):
            for j, b in enumerate(ix):
                energy[a, b] = block[i, j] * signs[i] * signs[j]
    K = energy[:n, :n].inv()
    N = -K * energy[:n, n:]
    J = energy[n:, n:] + energy[n:, :n] * N
    H = K.row_join(N).col_join(N.T.row_join(-J))
    sys = System(3, tuple("abcd"[:m]), H)
    check(sys.positive and sys.hamiltonian == energy)
    return sys


def verify(run, A):
    sys = response(run.G, A)
    m = sys.m
    x, p = run.x, run.p
    ward = trial(sys, aligned(sys, p[:m, :], x[m:, :]), aligned(sys, x[:m, :], -p[m:, :]))
    check(1 in reduce_axes(sys)["boosts"])
    # Angular dispersion computed first on the aligned phase space.
    roots = (A.inv() * run.G).charpoly().as_poly()
    angular = roots.as_expr().subs(roots.gen, v**2)
    for n in ((0, 1, 0), (sp.Rational(3, 5), 0, sp.Rational(4, 5))):
        # Compare to Gauss reduction of the reconstructed six-component Hessian per field.
        P, _ = sys.physical(n)
        poly = sp.Poly(P.det(method="domain-ge"), v, domain=sp.QQ).monic()
        z = (v**2 - n[0] ** 2) / (1 - n[0] ** 2)
        check(
            sp.expand(
                poly.as_expr() - (1 - n[0] ** 2) ** (2 * m) * roots.as_expr().subs(roots.gen, z)
            )
            == 0
        )
        check(
            sp.expand(sys.first_order(n).charpoly(v).as_expr() - v ** (2 * m) * poly.as_expr()) == 0
        )
    speeds = sp.Poly(angular, v, domain=sp.QQ).intervals(eps=sp.Rational(1, 10**8))
    check(sum(i for _, i in speeds) == 4 * m)
    return {
        "transverse": encode(A.tolist()),
        "angular": str(sp.factor(angular)),
        "positive_speeds": [[str(a), str(b), j] for (a, b), j in speeds if b > 0],
        "metric": negative(A - run.G) is None,
        "ward_slope": ward["slope"],
    }


def derivatives(xs, h):
    grad = sp.Matrix([sp.cancel(h.diff(t)) for t in xs])
    return grad, grad.jacobian(xs).applyfunc(sp.cancel)


def evaluate(xs, h, jets, raw, domain=()):
    check(isinstance(raw, dict) and {"state"} <= set(raw) <= {"state", "cap"})
    point = vector(raw["state"], len(xs))
    cap = number(raw.get("cap", "1"))
    check(cap > 0 and any(point))
    at = dict(zip(xs, point, strict=True))
    check(all(g.xreplace(at) != 0 for g in domain), "Проба вне области исходного закона")
    x = sp.Matrix(point)
    p, G = (sp.Matrix(obj.xreplace(at)) for obj in jets)
    value = h.xreplace(at)
    check(all(z.is_Rational for z in (*p, *G, value)), "Полюс в пробной точке")
    data = {
        "state": strings(point),
        "energy": str(value),
        "gradient": strings(p),
        "longitudinal": encode(G.tolist()),
        "pairing": str(x.dot(p)),
    }
    return x, p, G, cap, data


def probe(xs, h, jets, raw, domain=()):
    x, p, G, cap, data = evaluate(xs, h, jets, raw, domain)
    if x.dot(p) <= 0 or inertia(G)["positive"] < len(xs):
        return data | {"status": "energy_excluded"}
    run = bound(x, p, G)
    optimum = run.polynomial()
    lo, hi = map(sp.Rational, optimum["largest"])
    test, answers = run.solve(cap)
    # Pin down whether the optimum is actually attained by a rational endpoint.
    if lo < hi and lo > 0:
        check(not run.solve(lo)[1])
    best, candidates = run.solve(hi)
    check(candidates)
    solved = answers[:]
    if candidates[0] not in solved:
        solved.append(candidates[0])
    return data | {
        "status": test["status"],
        "minimum_squared": optimum,
        "frame": encode(run.S.tolist()),
        "test": test,
        "optimal_upper": best,
        "optimal_index": solved.index(candidates[0]),
        "admitted": len(answers),
        "responses": [verify(run, A) for A in solved],
    }
