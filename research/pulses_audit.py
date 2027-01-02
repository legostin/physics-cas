"""Independent indexed curvature, Maxwell and transfer checks."""

from itertools import product

import sympy as sp

from physics_cas.pulses import check
from physics_cas.pulses_check import verify

from .pulses_numerics import control


def geometry():
    c = sp.symbols("u v x y", real=True)
    u, _, x, y = c
    p, q, e = [sp.Function(name)(u) for name in "pqe"]
    ix = range(4)
    g = sp.diag(-p * x**2 - q * y**2, 0, 1, 1)
    g[0, 1] = g[1, 0] = -1
    gi = g.inv()
    check(g.det() == -1)

    def zero(a):
        check(a.expand() == 0, "Ненулевая компонента")

    def d(a, i):
        return a.diff(c[i])

    field = sp.zeros(4)
    field[0, 2] = e
    field[2, 0] = -e
    up = gi * field * gi
    zero(sum(field[i, j] * up[i, j] for i, j in product(ix, repeat=2)))
    for j in ix:
        zero(sum(d(up[i, j], i) for i in ix))
    conn = {}
    for i, j, k in product(ix, repeat=3):
        zero(d(field[j, k], i) + d(field[k, i], j) + d(field[i, j], k))
        conn[i, j, k] = (
            sum(gi[i, l] * (d(g[l, j], k) + d(g[l, k], j) - d(g[j, k], l)) for l in ix) / 2
        ).expand()
    R = {}
    for i, j, k, l in product(ix, repeat=4):
        R[i, j, k, l] = (
            d(conn[i, l, j], k)
            - d(conn[i, k, j], l)
            + sum(conn[i, k, m] * conn[m, l, j] - conn[i, l, m] * conn[m, k, j] for m in ix)
        ).expand()
    ric = sp.Matrix(4, 4, lambda i, j: sum(R[k, i, k, j] for k in ix))
    zero((ric * gi).trace())
    source = 2 * field * gi * field.T
    for i, j in product(ix, repeat=2):
        zero(ric[i, j] - source[i, j] - (p + q - 2 * e**2 if i == j == 0 else 0))

    def bivector(a, b, i):
        return int((a, b) == (0, i)) - int((a, b) == (i, 0))

    for i, j, k, l in product(ix, repeat=4):
        cur = sum(g[i, m] * R[m, j, k, l] for m in ix)
        a, b = [bivector(i, j, z) * bivector(k, l, z) for z in (2, 3)]
        zero(cur - p * a - q * b)
        weyl = (
            cur
            - (
                g[i, k] * ric[j, l]
                - g[i, l] * ric[j, k]
                - g[j, k] * ric[i, l]
                + g[j, l] * ric[i, k]
            )
            / 2
        )
        zero(weyl - (p - q) * (a - b) / 2)
    return {
        "coordinates": ["u", "v", "x", "y"],
        "determinant": -1,
        "connection_nonzero": sum(int(f != 0) for f in conn.values()),
        "riemann_components_checked": len(R),
        "weyl_components_checked": len(R),
        "W_uxux": "(p-q)/2",
        "W_uyuy": "(q-p)/2",
        "ricci_uu": "p+q",
        "einstein_residual_uu": "p+q-2*E^2",
        "maxwell_closure": 64,
        "maxwell_divergence": 4,
    }


def audit(results):
    for r in results.values():
        verify(r)
    return {"geometry": geometry(), "shooting": control()}
