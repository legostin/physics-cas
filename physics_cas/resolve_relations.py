"""Eliminate nuisance parameters and discover exact observable combinations."""

from fractions import Fraction as Q

from .contrast import dot
from .resolve_models import check


def describe(p, ids=()):
    """A triangular independent basis and all remaining dependencies.

    Box priors play no role here. Let R x + c denote the noiseless data.
    A retained combination v reports v R, v c, and its total error.
    """
    rows = [r for r in p.data if r.name not in p.anchors]
    labels = [r.name for r in rows]
    centers = [r.y for r in rows]
    matrix = [r.row for r in rows]
    constants = [r.fixed for r in rows]
    widths = [r.width for r in rows]
    for i in ids:
        q = p.probes[i]
        labels.append(q.name)
        centers.append(None)
        matrix.append(q.form.row)
        constants.append(q.form.offset)
        widths.append(q.width)
    n = len(p.names)
    m = len(matrix)
    order = sorted(range(n), key=lambda j: p.names[j] not in p.nuisance)
    basis = {}

    def reduce(row, weights):
        for j, (pivot, w) in basis.items():
            if a := row[j]:
                row = [u - a * v for u, v in zip(row, pivot, strict=True)]
                weights = [u - a * v for u, v in zip(weights, w, strict=True)]
        return row, weights

    def formula(row, w, offset=Q(0)):
        check(all(dot(w, (r[j] for r in matrix)) == row[j] for j in range(n)))
        bias = offset - dot(w, constants)
        error = dot(map(abs, w), widths)
        center = None
        if all(not a or c is not None for a, c in zip(w, centers, strict=True)):
            center = str(bias + dot(w, (c or Q(0) for c in centers)))
        return {
            "coefficients": {p.names[j]: str(a) for j, a in enumerate(row) if a},
            "constant": str(offset),
            "weights": {labels[j]: str(a) for j, a in enumerate(w) if a},
            "bias": str(bias),
            "error": str(error),
            "center": center,
        }

    relations = []
    clean = []
    for i, raw in enumerate(matrix):
        row, w = reduce(raw, [Q(int(t == i)) for t in range(m)])
        j = next((j for j in order if row[j]), None)
        if j is None:
            relations.append(formula(row, w))
        else:
            a = row[j]
            pivot = [v / a for v in row]
            weights = [v / a for v in w]
            basis[j] = pivot, weights
            if p.names[j] not in p.nuisance:
                clean.append(formula(pivot, weights))
    targets = {}
    for name, effect in p.effects.items():
        row, w = reduce(effect.top.row, [Q(0)] * m)
        if not any(row):
            targets[name] = formula(effect.top.row, [-v for v in w], effect.top.offset)
    return {
        "rank": len(basis),
        "identities": relations,
        "observables": clean,
        "numerators": targets,
    }
