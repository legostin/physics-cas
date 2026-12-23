"""Independent 5D field equations on a dyonic circle and invariant constitutive Hessian."""

from functools import lru_cache
from itertools import combinations

import sympy as sp

from .extend_polynomial import check
from .geometry import Metric
from .uplift_geometry import M, axes, d_star, r, wedge, z

Q, L, a, k = sp.symbols("Q L a k")
A = 2 + a**2 - 2 * k**2
U = 4 - a**2 - k**2
C = U - A
d, cs = sp.symbols("d cs")


def form(e, b):
    f = sp.zeros(5)
    f[0, 1] = -e
    f[2, 3] = r**2 * b
    return f - f.T


@lru_cache(maxsize=1)
def geometry():
    """Project the coordinate Einstein tensor onto horizontal and vertical blocks."""
    u = Q / r**2
    f = 1 - 2 * M / r + Q**2 / r**2 - L * r**2 / 3
    base = sp.diag(-f, 0, r**2 / (1 - z * z), r**2 * (1 - z * z), 0)
    base[0, 1] = base[1, 0] = 1
    eta = sp.Matrix([-k * Q / r, 0, 0, a * Q * z, 1])
    g = Metric(axes, base + eta * eta.T)
    check(sp.cancel(g.matrix.det(method="domain-ge") + r**4) == 0)
    normal = sp.eye(5)
    normal[4, 0] = -eta[0]
    normal[4, 3] = -eta[3]
    scalar = sp.cancel(sp.trace(g.inverse * g.ricci))
    einstein = (2 * g.ricci - g.matrix * scalar).applyfunc(sp.cancel)
    projected = (normal.T * einstein * normal).applyfunc(sp.cancel)
    rad = projected[0, 1]
    vert = projected[4, 4]
    ang = sp.cancel(projected[2, 2] / base[2, 2])
    check(projected == sp.diag(rad * base[:2, :2], ang * base[2:4, 2:4], vert).applyfunc(sp.cancel))
    check(sp.cancel((vert - rad + 2 * L) / u**2 - A) == 0)
    check(sp.cancel((ang - rad) / u**2 - U) == 0)
    check(sp.cancel(vert + 4 * L - (A - U / 2) * u**2) == 0)

    # D = d*u and B = u. Direct coordinate differentiation includes d eta.
    E = (A * u - 2 * L / u) / d
    H = C * u + 2 * L / u
    F = form(E, u)
    P = form(d * u, H)
    check(all(sp.cancel(t) == 0 for t in einstein - vert * g.matrix - F * g.inverse * P.T))
    eq = [sp.cancel(v + cs * w) for v, w in zip(d_star(P, g.inverse), wedge(F, F), strict=True)]
    check(not any(eq[1:]))
    check(sp.cancel(eq[0] / r**2 - (a * u * H - k * d * u**2 - 2 * cs * E * u)) == 0)
    # The two independent powers of radius determine d and the CS coupling.
    residual = sp.Poly(sp.cancel(eq[0] * d * r**2), r)
    roots = sp.solve(residual.all_coeffs(), (d, cs), dict=True)
    good = [root for root in roots if root[d] != 0]
    check(len(good) == 1)
    sol = good[0]
    check(sp.cancel(sol[d] - a * U / k) == 0 and sp.cancel(sol[cs] + a * sol[d] / 2) == 0)
    check(sp.cancel(eq[0].subs(sol, simultaneous=True)) == 0)
    return {
        "einstein": 15,
        "gauge": 5,
        "radial": str(sp.factor(rad)),
        "angular": str(sp.factor(ang)),
        "vertical": str(sp.factor(vert)),
        "vertical_gauge": str(sp.factor(eq[0])),
        "displacement": str(sp.factor(sol[d])),
        "chern": str(sp.factor(sol[cs])),
    }


@lru_cache(maxsize=1)
def hessian():
    """Vary all ten components of F, with invariant eigenvalues as implicit functions."""
    e, b, D, H, w, v, j = sp.symbols("e b D H w v j")
    order = list(combinations(range(5), 2))
    modes = sp.symbols("p:10")
    F = sp.zeros(5)
    for (i, l), p in zip(order, modes, strict=True):
        F[i, l] = p
    F[0, 1] = -F[0, 1]
    F = F - F.T
    s = sum(F[i, l] ** 2 * (-1 if i == 0 else 1) for i, l in order)
    # |*(F wedge F)|^2/4 = e² b² on the orbit of a regular parallel field.
    t = 0
    for i, l, m, n in combinations(range(5), 4):
        pf = F[i, l] * F[m, n] - F[i, m] * F[l, n] + F[i, n] * F[l, m]
        t += pf**2 * (1 if i == 0 else -1)
    point = dict.fromkeys(modes, 0) | {modes[0]: e, modes[7]: b}
    check(s.subs(point) == b**2 - e**2 and t.subs(point) == e**2 * b**2)
    # Along the two aligned variations use the supplied derivatives directly.
    # In transverse directions the first derivatives of both invariants vanish.
    aligned = [0, 7]
    transverse = [i for i in range(10) if i not in aligned]
    check(all(expr.diff(modes[i]).subs(point) == 0 for expr in (s, t) for i in transverse))
    jac = sp.Matrix([b * b - e * e, e * e * b * b]).jacobian([e, b])
    gradient = jac.T.inv() * sp.Matrix([D, -H])
    out = sum(
        (
            weight * sp.hessian(f, modes).subs(point)
            for f, weight in zip((s, t), gradient, strict=True)
        ),
        sp.zeros(10),
    )
    out[0, 0] = w
    out[7, 7] = -j
    out[0, 7] = out[7, 0] = v
    out = out.applyfunc(sp.factor)
    c = (e * D + b * H) / (e * e + b * b)
    expected = [w, c, c, D / e, -c, -c, -D / e, -j, -H / b, -H / b]
    check(all(sp.cancel(x - y) == 0 for x, y in zip(out.diagonal(), expected, strict=True)))
    # Plane waves along 4 and 2. Use the principal two-form n wedge polarization.
    speed = sp.Symbol("vph")

    def symbol(axis):
        xi = sp.zeros(5, 1)
        xi[0] = -speed
        xi[axis] = 1
        lift = sp.eye(5)
        cols = []
        for idx in range(1, 5):
            wave = xi * lift[:, idx].T - lift[:, idx] * xi.T
            cols.append(sp.Matrix([wave[i, l] * (-1 if (i, l) == (0, 1) else 1) for i, l in order]))
        transform = sp.Matrix.hstack(*cols)
        return (transform.T * out * transform).applyfunc(sp.factor)

    fibre = symbol(4)
    angular = symbol(2)
    check(fibre.is_diagonal() and sp.cancel(fibre[0, 0] - w * speed**2 + D / e) == 0)
    check(angular.extract([0, 2], [1, 3]) == sp.zeros(2))
    block = angular.extract([0, 2], [0, 2])
    theta = (b * D - e * H) / (e * e + b * b)
    check(
        sp.cancel(
            block.det() - (w * speed**2 - c) * (c * speed**2 - j) + (v - theta) ** 2 * speed**2
        )
        == 0
    )
    return {
        "order": [f"{i}{l}" for i, l in order],
        "entries": {
            f"{i},{l}": str(out[i, l]) for i in range(10) for l in range(i, 10) if out[i, l]
        },
        "fibre": list(map(str, fibre.diagonal())),
        "angular": list(map(str, block)),
    }
