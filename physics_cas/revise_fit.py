"""Exact minimax revision on sign cells, with LP lower bounds and attaining models."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product

import sympy as sp

from .campaign_closure import restore
from .contrast import dot
from .latent_fit import realize, strings
from .latent_lp import constraints, linear, negate, prepare, vector
from .latent_models import axis
from .repair_fit import unpack
from .revise_models import check


@dataclass
class Face:
    rows: list
    point: tuple
    fixed: tuple
    source: object
    changes: dict
    tag: int


def as_columns(columns):
    return {str(i): tuple((v, Q(0)) for v in col) for i, col in enumerate(columns)}


def faces(q, base, columns):
    """The last coordinate from the latent compiler is a constant, then replaced by t."""
    effects = as_columns((*columns, base))
    data = replace(q, effects=effects)
    setup = prepare(data, tuple(effects), "base")
    n = q.n
    red = len(columns)
    goal = negate(axis(n + red + 1, n + red))
    cost = [(goal, Q(0))]
    for i, x in enumerate(base):
        v = (Q(0),) * n + tuple(c[i] for c in columns)
        if any(v):
            cost.extend((a + (-abs(x),), Q(0)) for a in (v, negate(v)))

    def rows(signs, branch):
        raw = constraints(data, "project", setup, signs, branch)
        return cost + [(a[:-1] + (Q(0),), b - a[-1]) for a, b in raw]

    return rows, goal, len(setup[1])


def correction(columns, x, n, m):
    return tuple(sum((col[j] * x[n + i] for i, col in enumerate(columns)), Q(0)) for j in range(m))


def sample(face, base, columns, profile):
    n = face.source.n
    x = face.point
    shift = correction(columns, x, n, len(base))
    target = tuple(a + b for a, b in zip(base, shift, strict=True))
    check(all(abs(d) <= x[-1] * abs(a) for d, a in zip(shift, base, strict=True)))
    inv = dot(profile, x[:n]) if profile else None
    normalized = tuple(v / inv for v in profile) if inv else None
    model = realize(
        replace(face.source, effects=as_columns([target]), profile=normalized),
        ("0",),
        "base",
        x[:n] + (Q(1),),
    )
    restore(model, face.changes)
    out = {"correction": strings(shift), "adjusted": strings(target), "factorization": model}
    if profile:
        out["coupling"] = str(1 / inv) if inv else None
    return out


def optimize(variants, base, columns, profile, proof=None, *, retain=Q(0)):
    """Relax unsplit mixed signs only for lower bounds. Preserve all global minimizers."""
    best = None
    cells = []
    log = []

    def visit_variant(idx, p, changes):
        q = p.source
        build, goal, count = faces(q, base, columns)

        def visit(signs, branch):
            nonlocal best, cells
            check(len(log) < 4096, "Слишком много областей при уточнении модели")
            rows = build(signs, branch)
            sol = linear(rows, goal)
            rec = {"variant": idx, "signs": list(signs), "split": list(branch)}
            if "conflict" in sol:
                if proof:
                    proof.exclusion(rows, sol["conflict"])
                log.append(rec | sol)
                return
            value = -Q(sol["value"])
            if len(branch) < count and (best is None or value <= max(best, retain)):
                for sign in (-1, 1):
                    visit(signs, branch + (sign,))
                return
            prices = unpack(sol["dual"], len(rows))
            if proof:
                proof.unique(rows, goal, -value, [prices.get(i, Q(0)) for i in range(len(rows))])
            rec.update(lower=str(value), dual=sol["dual"])
            if len(branch) == count and (best is None or value <= best):
                if best is None or value < best:
                    best = value
                    cells = []
                # A positive dual multiplier forces equality on the entire
                # optimum face. This is used to eliminate variables in sparsification.
                tight = tuple(rows[i] for i in prices) + ((goal, -value),)
                cells.append(Face(rows, vector(sol, "point"), tight, q, changes, len(log)))
            log.append(rec)

        for signs in product((-1, 1), repeat=q.n):
            visit(signs, ())

    for idx, (p, changes) in enumerate(variants):
        visit_variant(idx, p, changes)
    out = {
        "basis": [strings(col) for col in columns],
        "branches": log,
        "minimum": None if best is None else str(best),
        "active": [f.tag for f in cells],
    }
    if best is None:
        out["status"] = "excluded"
        return out, []
    # Without a nonzero anchor condition a zero projected vector can enter
    # at unit radius. Only subunit revisions are certified as physical fits.
    if best >= 1:
        out["status"] = "no_subunit_fit"
        return out, []
    out["status"] = "possible"
    out["sample"] = sample(cells[0], base, columns, profile)
    for cell in cells:
        log[cell.tag]["point"] = strings(cell.point)
        if proof:
            proof.feasible(cell.rows, cell.point)
    return out, cells


def reduce_face(cell):
    """Parameterize the affine subspace forced by the dual optimum."""
    size = len(cell.point)
    mat = sp.Matrix([a + (b,) for a, b in cell.fixed])
    reduced, pivots = mat.rref()
    check(size not in pivots)
    free = [i for i in range(size) if i not in pivots]
    directions = [list(axis(size, j)) for j in free]
    for k, i in enumerate(pivots):
        for d, j in zip(directions, free, strict=True):
            d[i] = -Q(reduced[k, j])
    return tuple(map(tuple, directions))


def reconstruct(cases, base, columns, layer, idx):
    entry = layer["branches"][idx]
    p, changes = cases[entry["variant"]]
    build, goal, depth = faces(p.source, base, columns)
    check(len(entry["split"]) == depth)
    rows = build(entry["signs"], entry["split"])
    return rows, goal, p.source, changes


def recover(cases, base, columns, layer):
    cells = []
    for i in layer["active"]:
        record = layer["branches"][i]
        rows, goal, q, changes = reconstruct(cases, base, columns, layer, i)
        prices = unpack(record["dual"], len(rows))
        tight = tuple(rows[j] for j in prices) + ((goal, -Q(record["lower"])),)
        cells.append(Face(rows, vector(record, "point"), tight, q, changes, i))
    return cells
