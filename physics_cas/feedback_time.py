"""Invariant subspaces and rigorously enclosed constant-drive motion."""

from fractions import Fraction as Q
from math import factorial

import sympy as sp

from . import repair_fit as lp
from .contrast import dot
from .feedback_models import channel, check, unit


def combine(vectors, target):
    if not any(target):
        return [Q(0)] * len(vectors)
    if not vectors:
        return None
    try:
        coeff, params = sp.Matrix(vectors).T.gauss_jordan_solve(sp.Matrix(target))
    except ValueError:
        return None
    values = list(map(Q, coeff.xreplace(dict.fromkeys(params, sp.Integer(0)))))
    check(
        all(
            dot(col, values) == v for col, v in zip(zip(*vectors, strict=True), target, strict=True)
        )
    )
    return values


def equality_map(p):
    exact = [(i, r) for i, r in enumerate(p.data) if r.width == 0]
    forms = [r.row for _, r in exact]

    def apply(x, drive):
        image = []
        weights = []
        for i in range(len(p.fields)):
            c = combine(forms, channel(x, drive, unit(len(p.fields), i)))
            if c is None:
                return None
            w = {idx: -v for (idx, _), v in zip(exact, c, strict=True) if v}
            image.append(lp.interval(p.data, w)[0])
            weights.append(lp.pack(w))
        return tuple(image), weights

    return apply


def invariant(p, f):
    """Start from velocity and acceleration. If -A on their Krylov span
    is fixed by the measurements, all solutions agree for every time.
    """
    apply = equality_map(p)
    initial = apply(f.x, f.drive)
    if initial is None:
        return None
    acc, weights = initial
    basis = []
    images = []
    steps = []
    pending = [f.v, acc]
    for vec in pending:
        if combine(basis, vec) is not None:
            continue
        action = apply(vec, (Q(0),) * len(p.inputs))
        if action is None:
            return None
        value, proof = action
        basis.append(vec)
        images.append(value)
        pending.append(value)
        steps.append(
            {"basis": list(map(str, vec)), "image": list(map(str, value)), "weights": proof}
        )
    check(len(basis) <= len(p.fields))
    for step, image in zip(steps, images, strict=True):
        step["coordinates"] = list(map(str, combine(basis, image)))
    return {"acceleration": list(map(str, acc)), "weights": weights, "space": steps}


def product(a, b):
    values = [x * y for x in a for y in b]
    return min(values), max(values)


def total(items):
    lo = hi = Q(0)
    for a, b in items:
        lo += a
        hi += b
    return lo, hi


def pair(v):
    return v, v


def norm(v):
    return max(abs(x) for span in v for x in span)


def bound(p, f, entries, point):
    cert = invariant(p, f)
    n = len(p.fields)
    t = f.time
    # When the trajectory is forced, evaluate on a single feasible
    # representative. Otherwise use the outer box of all coefficients.
    matrix = (
        [pair(Q(x)) for x in point]
        if cert
        else [tuple(map(Q, entries[k]["range"])) for k in p.names]
    )

    def apply(vec, drive):
        extended = tuple(vec) + tuple(pair(-a) for a in drive)
        return [
            total(product(matrix[p.index(i, j)], (-b, -a)) for j, (a, b) in enumerate(extended))
            for i in range(n)
        ]

    def project(v):
        return total(product(pair(a), b) for a, b in zip(f.readout, v, strict=True))

    zero = (Q(0),) * len(p.inputs)
    even = apply(map(pair, f.x), f.drive)
    odd = apply(map(pair, f.v), zero)
    r = max(sum(max(map(abs, matrix[p.index(i, j)])) for j in range(n)) for i in range(n)) * t * t
    c = (norm(even) + abs(t) * norm(odd)) * t * t * sum(map(abs, f.readout))
    terms = [pair(dot(f.x, f.readout) + t * dot(f.v, f.readout))]
    # Subtract free flight. Each parity obeys the length-n recurrence
    # of the characteristic polynomial of -A for each admissible matrix.
    onset = None
    for k in range(1, max(n, p.order) + 1):
        for j, vec in ((2 * k, even), (2 * k + 1, odd)):
            lo, hi = project(vec)
            if onset is None and (lo or hi):
                onset = {
                    "status": "forced" if lo > 0 or hi < 0 else "unresolved",
                    "order": j,
                    "derivative": [str(lo), str(hi)],
                }
            if k <= p.order:
                terms.append(product((lo, hi), pair(t**j / factorial(j))))
        if k == n and onset is None:
            onset = {"status": "free"}
            c = Q(0)
            break
        even = apply(even, zero)
        odd = apply(odd, zero)
    j = 2 * p.order + 2
    ratio = r / ((j + 1) * (j + 2))
    check(ratio < 1 or not c, "Увеличьте order или сократите время прогноза")
    tail = c * r**p.order / factorial(j) / (1 - ratio) if c else Q(0)
    if onset["status"] == "free":
        # Later interval products can lose the correlations behind exact zeros.
        l, h = terms[0]
        tail = Q(0)
    else:
        l, h = total(terms)
    return {
        "name": f.name,
        "onset": onset,
        "invariant": cert,
        "partial": [str(l), str(h)],
        "ratio": str(ratio),
        "tail": str(tail),
        "range": [str(l - tail), str(h + tail)],
    }
