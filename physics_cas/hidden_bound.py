"""Uniform energy and light-cone margins for real quadratic volume interactions."""

import sympy as sp

from .causality_symbol import check, negative
from .uplift_system import encode


def decomposition(space, weights):
    """Recognize Q(p,q) (1 + H(x,y)) and certify bounds in the Gram norm."""
    if space.m != 3:
        return None
    z = space.xs[:-2]
    y = space.xs[-2:]
    f = space.density(weights)
    base = f.xreplace(dict.fromkeys(z, 0))
    if base == 0:
        return None
    A = sp.hessian(base, y) / 2
    if (
        A.free_symbols
        or negative(A) is not None
        or base.expand() != (sp.Matrix(y).dot(A * sp.Matrix(y))).expand()
    ):
        return None
    H = sp.hessian(sp.cancel(f / base), z) / 2
    if H.free_symbols or sp.expand(f - base * (1 + sp.Matrix(z).dot(H * sp.Matrix(z)))) != 0:
        return None
    D = sp.diag(*(1 if str(k)[1] == str(k)[2] else 2 for k in z))

    def bounds(M):
        r = [sum(abs(c) for c in M.row(i)) - abs(M[i, i]) for i in range(M.rows)]
        return min(M[i, i] - r[i] for i in range(M.rows)), max(
            M[i, i] + r[i] for i in range(M.rows)
        )

    _, lam = bounds(A)
    alpha, beta = bounds(D.inv() * H)
    if alpha <= lam:
        return None
    check(negative(lam * sp.eye(2) - A) is None)
    check(negative(H - alpha * D) is None and negative(beta * D - H) is None)
    return A, H, D, lam, alpha, beta


def margins(lam, alpha, beta, r):
    b = 1 + beta * r**2
    d = alpha - 4 * beta**2 * r**2
    c = 1 - 4 * beta * lam * r**4 - 6 * b * lam * r**2
    energy = 1 - lam * (14 * b * r**2 + 44 * beta * r**4)
    return {
        "factor": b,
        "transverse": d,
        "longitudinal": c,
        "cone": c * d - lam * b**2,
        "energy": energy,
    }


def certificate(space, weights):
    decomp = decomposition(space, weights)
    if not decomp:
        return None
    A, H, _, lam, alpha, beta = decomp
    r = sp.S.One
    while True:
        values = margins(lam, alpha, beta, r)
        if min(values.values()) > 0:
            return {
                "norm_squared": str(r),
                "volume": encode(A.tolist()),
                "gram": encode(H.tolist()),
                "lambda": str(lam),
                "lower": str(alpha),
                "upper": str(beta),
                "margins": {k: str(v) for k, v in values.items()},
            }
        r /= 2
