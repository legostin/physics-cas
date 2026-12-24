"""Enumerate minimum-support equations on the whole optimal face, retaining aliases."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

from .contrast import dot
from .latent_fit import strings
from .latent_lp import add_eq, linear, merge, vector
from .revise_fit import correction, reduce_face
from .revise_models import check, matrix
from .revise_transfer import evaluate


def hidden(library, m):
    """A polynomial that is invisible on all training edges may change the new one."""
    mat = matrix([t.values for t in library], m)
    for v in mat.nullspace():
        extra = dot([t.extra for t in library], v)
        if extra:
            return {t.name: str(Q(a / extra)) for t, a in zip(library, v, strict=True) if a}
    return None


def classes(terms, size, m, use_future):
    groups = {}
    for combo in combinations(terms, size):
        cols = [t.values for t in combo]
        rows = matrix(cols, m).T
        if combo and use_future:
            rows = rows.row_join(sp.Matrix([t.extra for t in combo]))
        form, pivots = rows.rref()
        if len(pivots) != size or any(i >= m for i in pivots):
            continue
        groups.setdefault(tuple(form), []).append(combo)
    return groups.values()


def coordinates(combo, columns, m):
    """Linear map from the independent training basis to one sparse formula."""
    sparse = matrix([t.values for t in combo], m)
    full = matrix(columns, m)
    pivots = sparse.T.rref()[1]
    transform = (
        sparse[list(pivots), :].inv() * full[list(pivots), :]
        if pivots
        else sp.zeros(0, len(columns))
    )
    missing = full - sparse * transform
    return (
        tuple(tuple(map(Q, row)) for row in transform.tolist()),
        tuple(tuple(map(Q, row)) for row in missing.tolist() if any(row)),
    )


def subspace(cell, directions, equalities, n):
    rows = [(tuple(dot(a, d) for d in directions), b - dot(a, cell.point)) for a, b in cell.rows]
    for eq in equalities:
        v = (Q(0),) * n + eq + (Q(0),)
        add_eq(rows, tuple(dot(v, d) for d in directions), -dot(v, cell.point))
    for i, (a, b) in enumerate(rows):
        if not any(a) and b < 0:
            return rows, {"conflict": {str(i): "1"}}
    if not directions:
        return rows, {"point": []}
    return rows, linear(rows, (Q(0),) * len(directions))


def identify(design, columns, cells, key, proof=None):
    n = design.source.n
    m = len(design.source.rows)
    library = design.dictionary
    use_future = key in design.responses
    terms = [t for t in library if any(t.values)]
    directions = [reduce_face(cell) for cell in cells]
    failed = []
    examined = 0
    for size in range(len(columns) + 1):
        examined += comb(len(terms), size)
        check(examined <= 20000, "Слишком много вариантов формулы")
        fits = []
        for group in classes(terms, size, m, use_future):
            combo = group[0]
            labels = [[t.name for t in v] for v in group]
            transform, eq = coordinates(combo, columns, m)
            records = []
            aliases = None
            matched = False
            for j, (cell, dirs) in enumerate(zip(cells, directions, strict=True)):
                rows, record = subspace(cell, dirs, eq, n)
                if "conflict" in record:
                    if proof and dirs:
                        proof.exclusion(rows, record["conflict"])
                    records.append(record)
                    continue
                matched = True
                point = vector(record, "point")
                realized = tuple(
                    v + sum((a * d[i] for a, d in zip(point, dirs, strict=True)), Q(0))
                    for i, v in enumerate(cell.point)
                )
                check(all(dot(a, realized) <= b for a, b in cell.rows))
                coeff = [dot(t, realized[n:-1]) for t in transform]
                check(all(coeff))
                shift = correction(columns, realized, n, m)
                check(
                    all(
                        sum((a * t.values[i] for a, t in zip(coeff, combo, strict=True)), Q(0)) == v
                        for i, v in enumerate(shift)
                    )
                )
                if aliases is None:
                    aliases = [coordinates(other, columns, m)[0] for other in group[1:]]
                record["aliases"] = [
                    strings(dot(v, realized[n:-1]) for v in change) for change in aliases
                ]
                if proof:
                    proof.feasible(cell.rows, realized)
                record.update(sample=strings(coeff), branch=cell.tag, parameters=strings(realized))
                if use_future:
                    transfer = tuple(
                        sum((t.extra * v[k] for t, v in zip(combo, transform, strict=True)), Q(0))
                        for k in range(len(columns))
                    )
                    record["forecast"] = evaluate(
                        design, design.responses[key], transfer, rows, cell, dirs, proof
                    )
                records.append(record)
            item = {"equations": labels, "faces": records}
            if matched:
                if use_future:
                    for field in ("prediction", "uniform"):
                        item[field] = merge(
                            [
                                span
                                for rec in records
                                if "forecast" in rec
                                for span in rec["forecast"][field]["ranges"]
                            ]
                        )
                fits.append(item)
            else:
                failed.append(item)
        if fits:
            out = {
                "terms": size,
                "families": fits,
                "excluded": failed,
                "formula_count": sum(len(item["equations"]) for item in fits),
                "directions": [list(map(strings, dirs)) for dirs in directions],
            }
            if use_future:
                out["invisible"] = hidden(library, m)
                for field in ("prediction", "uniform"):
                    out[field] = merge([span for item in fits for span in item[field]])
            return out
    raise ArithmeticError("Не найдено представление оптимальной поправки")


def frontier(design, columns, cases, base, layer, proof):
    """Best tolerance at fixed sparsity. Every smaller support extends to a basis of this size."""
    from .repair_fit import unpack
    from .revise_fit import Face, reconstruct, sample

    size, limit = design.frontier
    size = min(size, len(columns))
    terms = [t for t in design.dictionary if any(t.values)]
    check(comb(len(terms), size) <= 20000, "Слишком много наборов для границы сложности")
    eligible = {}
    for i, entry in enumerate(layer["branches"]):
        if "lower" in entry and Q(entry["lower"]) <= limit:
            eligible[i] = reconstruct(cases, base, columns, layer, i)
    out = {"terms": size, "ceiling": str(limit), "branches": list(eligible), "trials": []}
    best = None
    if not eligible:
        return out | {"status": "above_ceiling"}
    for group in classes(terms, size, len(base), False):
        transform, eq = coordinates(group[0], columns, len(base))
        record = {"equations": [[t.name for t in v] for v in group], "bounds": []}
        for i, (outer, goal, q, changes) in eligible.items():
            rows = list(outer)
            for a in eq:
                add_eq(rows, (Q(0),) * q.n + a + (Q(0),), Q(0))
            sol = linear(rows, goal)
            record["bounds"].append(sol)
            if "conflict" in sol:
                if proof:
                    proof.exclusion(rows, sol["conflict"])
                continue
            val = -Q(sol["value"])
            if proof:
                prices = unpack(sol["dual"], len(rows))
                proof.unique(rows, goal, -val, [prices.get(k, Q(0)) for k in range(len(rows))])
            if val <= limit and (best is None or val < best):
                best = val
                point = vector(sol, "point")
                cell = Face(rows, point, (), q, changes, i)
                out.update(
                    sample=sample(cell, base, columns, design.profile),
                    trial=len(out["trials"]),
                    branch=i,
                    coefficients=strings(dot(v, point[q.n : -1]) for v in transform),
                )
                if proof:
                    proof.feasible(rows, point)
        out["trials"].append(record)
    if best is None:
        return out | {"status": "above_ceiling"}
    return out | {"status": "possible", "minimum": str(best)}
