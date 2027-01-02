"""Independent coordinate calculation and numerical scale checks for study 116."""

from fractions import Fraction as Q
from itertools import product

import mpmath as mp
import sympy as sp

from physics_cas.rosen import check
from physics_cas.rosen_check import verify


def geometry():
    """Build all Christoffel symbols from the metric before specifying the radius."""
    s = sp.Symbol("s", real=True)
    a, w, e = [sp.Function(i)(s) for i in "awe"]
    g = sp.diag(0, 0, a * a * sp.exp(2 * w), a * a * sp.exp(-2 * w))
    g[0, 1] = g[1, 0] = -a * a
    gi = g.inv()
    check(g.det() == -(a**8))
    F = sp.zeros(4)
    F[0, 2] = e * a * sp.exp(w)
    F[2, 0] = -F[0, 2]
    Z = range(4)

    def D(f, i):
        return f.diff(s) if i == 0 else sp.S.Zero

    def zero(f):
        check(sp.simplify(f) == 0, "Ненулевая компонента")

    raised = gi * F * gi
    stress = 2 * F * gi * F.T
    zero(sum(F[i, j] * raised[i, j] for i, j in product(Z, repeat=2)))
    for j in Z:
        zero(sum(D(a**4 * raised[i, j], i) for i in Z))
    G = {}
    for i, j, k in product(Z, repeat=3):
        zero(D(F[j, k], i) + D(F[k, i], j) + D(F[i, j], k))
        G[i, j, k] = sp.simplify(
            sum(gi[i, l] * (D(g[l, j], k) + D(g[l, k], j) - D(g[j, k], l)) for l in Z) / 2
        )
    for i, j in product(Z, repeat=2):
        R = sum(
            D(G[k, i, j], k)
            - D(G[k, i, k], j)
            + sum(G[k, k, l] * G[l, i, j] - G[k, j, l] * G[l, i, k] for l in Z)
            for k in Z
        )
        target = 2 * (1 - w.diff(s) ** 2 - e**2) if i == j == 0 else 0
        zero((R - stress[i, j]).subs(a, 1 / sp.cosh(s)).doit() - target)
    L, P, B, m = sp.symbols("L P B m", real=True, nonzero=True)
    u = gi * sp.Matrix([-(P**2 * gi[2, 2] + B**2 * gi[3, 3] + m**2) * a * a / (2 * L), -L, P, B])
    zero((u.T * g * u)[0] + m**2)
    for i in Z:
        zero(u[0] * u[i].diff(s) + sum(G[i, j, k] * u[j] * u[k] for j, k in product(Z, repeat=2)))
    return {
        "connection_nonzero": sum(int(v != 0) for v in G.values()),
        "einstein_components": 16,
        "einstein_residual_ss": "2(1-w'(s)^2-e(s)^2)",
        "maxwell_closure": 64,
        "maxwell_divergence": 4,
        "geodesic_components": 4,
        "null_field": True,
        "norm_checked": True,
    }


def numerical(demo):
    """Do not substitute the harmonic recurrence into these integrals."""
    with mp.workdps(48):

        def display(x):
            return mp.nstr(x, 16)

        data = []
        for n in demo["orders"]:
            # Mesh breakpoints are fixed across the three runs.
            grid = [mp.pi * j / 8 for j in range(9)]

            def w(t, n=n):
                return mp.sin(n * t) ** 4 / 4

            def f(t, n=n):
                return 1 - (n * mp.cos(n * t) * mp.sin(n * t) ** 3) ** 2

            A, B = [mp.quad(lambda t, k=k: mp.exp(k * w(t)), grid) for k in (-2, 2)]
            mean = mp.quad(f, grid) / mp.pi
            check(abs(mean - (1 - mp.mpf(5) * n * n / 128)) < mp.mpf("1e-40"))
            data.append([display(z) for z in (A, B, mean)])

        check(len({tuple(row[:2]) for row in data}) == 1)

        def q(x):
            v = Q(x)
            return mp.mpf(v.numerator) / v.denominator

        sensor = demo["sensor"]

        def signals(x):
            t = mp.asin(mp.sqrt(x))
            return [1 - (n * mp.cos(n * t) * mp.sin(n * t) ** 3) ** 2 for n in (1, 2, 3)]

        def crossing(x):
            a, b, c = signals(x)
            return a - 2 * b + c

        l, r = map(q, sensor["crossing"]["bracket"])
        x = mp.findroot(crossing, (l, r), solver="bisect", maxsteps=180)
        v = signals(x)
        separation = v[0] - v[1]
        check(l < x < r and q(sensor["lower"]) <= separation <= q(sensor["upper"]))
        check(abs(separation - (v[1] - v[2])) < mp.mpf("1e-40"))
        phase = mp.asin(mp.sqrt(x)) / mp.pi
        return {
            "columns": ["I_minus", "I_plus", "mean"],
            "values": data,
            "T": display(mp.tanh(mp.pi)),
            "peak_x": display(x),
            "s_over_pi": [display(phase), display(1 - phase)],
            "readings": list(map(display, v)),
            "gap": display(separation),
            "noise_boundary": display(separation / 2),
            "scope": "Rounded checks. Exact inequalities and uniqueness are in the Lean file.",
        }


def audit(results):
    for r in results.values():
        verify(r)
    return {"tensor": geometry(), "demo": numerical(results["demo"])}
