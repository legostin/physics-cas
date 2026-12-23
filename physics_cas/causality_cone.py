"""Search the full metric cone using continuous symmetries and polynomial signs."""

from functools import lru_cache
from itertools import combinations, pairwise

import sympy as sp

from .causality_symbol import check, negative, pairing, strings


@lru_cache(maxsize=128)
def generator(dim, m, i, j):
    """Infinitesimal rotation or boost on all two-forms. Time has index 0."""
    A = sp.zeros(1 + dim)
    A[i, j] = 1
    A[j, i] = 1 if i == 0 else -1
    pairs = list(combinations(range(1 + dim), 2))
    n = len(pairs)
    h = sp.zeros(n * m)
    for f in range(m):
        indices = [f * dim + k if k < dim else m * dim + f * (n - dim) + k - dim for k in range(n)]
        for l, (a, b) in enumerate(pairs):
            F = sp.zeros(1 + dim)
            F[a, b] = -1 if a == 0 else 1
            F[b, a] = -F[a, b]
            delta = A * F + F * A.T
            for k, (c, d) in enumerate(pairs):
                h[indices[k], indices[l]] = delta[c, d] * (-1 if c == 0 else 1)
    return sp.ImmutableMatrix(h)


def reduce_axes(sys):
    """Use symmetries of the actual Hessian, independent of model labels."""

    def invariant(i, j):
        mixed = sys.hessian * generator(sys.dim, sys.m, i, j)
        return mixed == -mixed.T

    axes = list(range(1, sys.dim + 1))
    boosts = [i for i in axes if invariant(0, i)]
    keep = [i for i in axes if i not in boosts]
    rotations = []
    for i, j in combinations(keep[:], 2):
        if i in keep and j in keep and invariant(i, j):
            rotations.append([i, j])
            keep.remove(j)
    return {"boosts": boosts, "rotations": rotations, "axes": keep or [1]}


def witness(sys, n):
    M = sys.temporal(n, 1)
    vec = negative(M)
    if vec is None:
        return None
    value = pairing(vec, M)
    check(value < 0 and sum(x**2 for x in n) == 1)
    return {"normal": strings(n), "amplitude": strings(vec), "value": str(value)}


def violation(poly):
    """An even-degree polynomial with positive leading coefficient is nonnegative
    on the real line exactly when all its real roots have even multiplicity."""
    if poly.is_zero:
        return None
    if poly.degree() == 0:
        return sp.S.Zero if poly.LC() < 0 else None
    if poly.LC() < 0 or poly.degree() % 2:
        a = sp.S.One
        while min(poly.eval(a), poly.eval(-a)) >= 0:
            a *= 2
        return a if poly.eval(a) < 0 else -a
    if not any(mult % 2 for _, mult in poly.intervals()):
        return None
    eps = sp.S.Half
    while True:
        ends = [interval for interval, _ in poly.intervals(eps=eps)]
        for (_, right), (left, _) in pairwise(ends):
            point = (right + left) / 2
            if poly.eval(point) < 0:
                return point
        eps /= 2


def plane(sys, i, j):
    """Test every unit normal in an oriented coordinate plane. Pure axes checked separately."""
    z = sp.Symbol("z")
    n = [sp.S.Zero] * sys.dim
    n[i - 1], n[j - 1] = 1 - z**2, 2 * z
    scale = 1 + z**2
    M = sys.temporal(n, scale).applyfunc(sp.expand)
    # det(lambda I + M) has nonnegative coefficients iff real symmetric M is PSD.
    coeff = (-M).charpoly().all_coeffs()[1:]
    degrees = []
    for order, c in enumerate(coeff, 1):
        p = sp.Poly(c, z, domain=sp.QQ)
        degrees.append(None if p.is_zero else int(p.degree()))
        t = violation(p)
        if t is not None:
            direction = [u.subs(z, t) / scale.subs(z, t) for u in n]
            bad = witness(sys, direction)
            check(bad is not None)
            return {"plane": [i, j], "coefficient": order, "parameter": str(t), "witness": bad}
    return {"plane": [i, j], "degrees": degrees}


def multiplier(sys):
    """An optional all-dimensional sufficient certificate, also valid without symmetry."""
    d = sys.dim
    b = d * (d - 1) // 2
    for origin, M, stride in (("electric", sys.K, d), ("magnetic", sys.J, b)):
        for axis in range(stride):
            index = list(range(axis, M.rows, stride))
            weights = M.extract(index, index)
            S = system_shift(weights, d, b)
            if negative(sys.hessian - S) is None:
                return {
                    "source": origin,
                    "index": axis,
                    "weights": [strings(r) for r in weights.tolist()],
                }
    return None


def system_shift(weights, d, b):
    return sp.diag(
        sp.kronecker_product(weights, sp.eye(d)), -sp.kronecker_product(weights, sp.eye(b))
    )


def cone(sys, normals):
    """Only certify the entire cone under strict energy positivity."""
    if not sys.positive:
        return {"status": "energy_failed"}
    points = [*normals]
    for i in range(sys.dim):
        points.append(tuple(sp.eye(sys.dim)[:, i]))
    for n in points:
        for orient in (n, tuple(-a for a in n)):
            bad = witness(sys, orient)
            if bad is not None:
                return {"status": "outside", "witness": bad}
    certificate = multiplier(sys)
    if certificate:
        return {"status": "inside", "multiplier": certificate}
    symmetry = reduce_axes(sys)
    axes = symmetry["axes"]
    result = {"symmetry": symmetry, "planes": []}
    for i, j in combinations(axes, 2):
        cert = plane(sys, i, j)
        if "witness" in cert:
            return result | cert | {"status": "outside"}
        result["planes"].append(cert)
    return result | {"status": "inside" if len(axes) <= 2 else "unresolved"}
