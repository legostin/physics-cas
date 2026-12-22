"""Exact minimum-mode interpolation of responses at arbitrary material compositions."""

from dataclasses import dataclass

import sympy as sp

from .bands import ONE, ZERO, dot
from .matter import Mode
from .responses import primitive


@dataclass(frozen=True)
class Obstruction:
    kind: str
    # Zero-sum weights in the original source order, including the anchor.
    weights: tuple
    other: tuple = ()


def contrast(axis):
    v = primitive(axis)
    return tuple(map(sp.Integer, (-sum(v), *v)))


def factors(charges, points):
    """Return modes or an explicit violation of reciprocity, positivity or flatness.

    With D, F the source and response differences, the necessary Gram matrix
    DᵀF is eliminated by congruence. Keep the change of basis so a rejected
    pivot remains a test in the *original* coordinates.
    """
    if not charges or set(charges) != set(points):
        raise ValueError("Для каждого источника нужен один отклик")
    q = sp.Matrix(list(charges.values())).T
    p = sp.Matrix([points[s] for s in charges]).T
    if q.shape != p.shape or not all(v.is_Rational for v in (*p, *q)):
        raise ValueError("Нужны рациональные заряды и отклики одинаковой размерности")
    m = q.cols
    origin = sp.ones(1, m - 1)
    d = q[:, 1:] - q[:, 0] * origin
    f = p[:, 1:] - p[:, 0] * origin
    c = d.T * f
    basis = [sp.eye(m - 1)[:, i] for i in range(m - 1)]
    for i in range(m - 1):
        for j in range(i):
            if c[i, j] != c[j, i]:
                return Obstruction("reciprocity", contrast(basis[i]), contrast(basis[j]))
    modes = []
    rest = p[:, 0]
    while basis:
        gram = sp.Matrix.hstack(*basis)
        gram = gram.T * c * gram
        for i, v in enumerate(basis):
            if gram[i, i] < 0:
                return Obstruction("negative", contrast(v))
            # Try short cuts before elimination. For equal diagonals
            # these hit the exact boundary |Gij| = Gii in one step.
            for j in range(i):
                if gram[i, i] + gram[j, j] < 2 * abs(gram[i, j]):
                    return Obstruction("negative", contrast(v - sp.sign(gram[i, j]) * basis[j]))
        pivot = next((i for i in range(len(basis)) if gram[i, i] > 0), None)
        if pivot is None:
            for v in basis:
                if any(f * v) or (d * v).dot(p[:, 0]):
                    return Obstruction("flat", contrast(v))
            break
        v = basis[pivot]
        h, axis = d * v, f * v
        denom = gram[pivot, pivot]
        beta = h.dot(p[:, 0])
        modes.append(Mode(tuple(axis), beta - q[:, 0].dot(axis), denom))
        rest -= axis * (beta / denom)
        basis = [u - v * (gram[pivot, j] / denom) for j, u in enumerate(basis) if j != pivot]
    if any(rest):
        modes.append(Mode(tuple(rest), ONE - q[:, 0].dot(rest), ONE))
    if len(modes) != p.rank():
        raise ArithmeticError("Число мод не совпало с рангом откликов")
    for s in charges:
        if response(modes, charges[s]) != tuple(points[s]):
            raise ArithmeticError("Обратная подстановка не воспроизводит отклик")
    return tuple(modes)


def response(modes, charge):
    out = [ZERO] * len(charge)
    for m in modes:
        for j, x in enumerate(m.signal(charge)):
            out[j] += x
    return tuple(out)


def combination(weights, rows):
    return tuple(dot(weights, col) for col in zip(*rows, strict=True))


def unmeasured(charges, source, row):
    """Split a probe at a weighted source into known data or a hidden mode.

    An unseen mode has axis perpendicular to every measured source difference.
    If neither the probe nor the effective source difference is in their span,
    find such an axis giving a strictly positive and/or negative response.
    """
    q = sp.Matrix(list(charges.values())).T
    m = q.cols
    h = sp.Matrix(source)
    r = sp.Matrix(row)
    d = q[:, 1:] - q[:, 0] * sp.ones(1, m - 1)
    invisible = d.T.nullspace()
    # Prefer direct interpolation, then use reciprocity in the other slot.
    for swap, x, y in ((False, h, r), (True, r, h)):
        if all(not v.dot(x) for v in invisible):
            if m == 1:
                coefficients = ()
            else:
                sol, params = d.gauss_jordan_solve(x)
                coefficients = tuple(sol.xreplace(dict.fromkeys(params, ZERO)))
            return {
                "swap": swap,
                "weights": (-sum(coefficients, ZERO), *coefficients),
                "row": tuple(y),
            }
    a = next(v for v in invisible if v.dot(h))
    b = next(v for v in invisible if v.dot(r))
    rays = {}
    for x in (a, b, a + b, a - b):
        change = x.dot(h) * x.dot(r)
        if change:
            rays[int(sp.sign(change))] = tuple(x)
    # When the restricted forms are independent there are rays of both signs,
    # even if the simple trial vectors happened to miss one.
    if len(rays) < 2:
        mat = sp.Matrix.hstack(*invisible)
        test = sp.Matrix.hstack(h, r).T * mat
        if test.rank() == 2:
            for sign in (-1, 1):
                sol, params = test.gauss_jordan_solve(sp.Matrix([1, sign]))
                rays[sign] = tuple(mat * sol.xreplace(dict.fromkeys(params, ZERO)))
    if not rays:
        raise ArithmeticError("Не найдено невидимое направление")
    return {"rays": rays}


def links(charges, rows):
    """Basis of nonzero observable combinations for one extrapolated source.

    For a fixed contrast outside span(D), invisible positive modes vanish
    identically on a row iff the row belongs to span(D). Intersect that
    space with the span of the supplied instrument rows. Independent columns
    on each side remove all trivial relations before taking the kernel.
    """
    q = sp.Matrix(list(charges.values())).T
    instruments = sp.Matrix(rows).T
    d = 1000 * (q[:, 1:] - q[:, 0] * sp.ones(1, q.cols - 1))
    pivots = instruments.rref()[1]
    joint = instruments[:, list(pivots)].row_join(-d[:, list(d.rref()[1])])
    for v in joint.nullspace():
        coeff = [ZERO] * len(rows)
        for j, k in enumerate(pivots):
            coeff[k] = v[j]
        yield tuple(coeff), tuple(instruments * sp.Matrix(coeff))
