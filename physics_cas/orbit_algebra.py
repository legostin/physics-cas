"""Affine Lie algebra of the fibers of a polynomial observation map."""

from itertools import combinations

import sympy as sp

from .coherence_rank import pivots
from .orbit_models import check


def equations(f, variables):
    """Each row annihilates the flattened affine matrix. No sampling."""
    n = len(variables)
    rows = {}
    for powers, a in sp.Poly(f, *variables).terms():
        for i, k in enumerate(powers):
            if not k:
                continue
            base = list(powers)
            base[i] -= 1
            for j in range(n + 1):
                key = base.copy()
                if j < n:
                    key[j] += 1
                row = rows.setdefault(tuple(key), [0] * (n * (n + 1)))
                row[i * (n + 1) + j] += a * k
    return list(rows.values())


def field(v, n):
    a = sp.Matrix(n, n + 1, list(v)).col_join(sp.zeros(1, n + 1))
    pivot = next((a[i, n] for i in range(n) if all(a[i, j] == 0 for j in range(n)) and a[i, n]), 1)
    return a / pivot


def delta(f, x, d):
    return sp.expand(sum(v * sp.diff(f, k) for k, v in zip(x, d, strict=True) if v))


def flow(a, s):
    """Exponentiation in the augmented representation. Stop only at actual nilpotence."""
    total = term = sp.eye(a.rows)
    for k in range(1, a.rows + 1):
        term = term * a / k
        if term.is_zero_matrix:
            return total
        total += term * s**k
    return None


def describe(p, a, observed, s, proof):
    x = p.variables
    aug = sp.Matrix([*x, 1])
    d = list((a * aug)[:-1])

    def named(v):
        return {str(k): str(w) for k, w in zip(x, v, strict=True) if w}

    def changes(keys):
        return {k: str(w) for k in keys if (w := delta(p.functions[k], x, d))}

    item = {"field": named(d), "targets": changes(p.targets), "probes": changes(p.probes)}
    matrix = flow(a, s)
    for name in observed:
        check(delta(p.functions[name], x, d) == 0)
    if matrix is None:
        if proof:
            proof.derivative(p, observed, d)
        return item
    moved = list((matrix * aug)[:-1])
    sub = dict(zip(x, moved, strict=True))
    check((matrix * matrix.subs(s, -s)).applyfunc(sp.expand) == sp.eye(len(x) + 1))

    def change(f):
        return sp.expand(f.xreplace(sub) - f)

    check(all(change(p.functions[k]) == 0 for k in observed))
    targets = {k: change(p.functions[k]) for k in p.targets}
    sources = {k: change(f) for k, f in p.sources.items()}
    result = {
        "map": named(moved),
        "target_change": {k: str(v) for k, v in targets.items()},
        "source_change": {k: str(v) for k, v in sources.items()},
    }
    # When a coordinate translates by one, flowing back to its zero
    # hyperplane gives simultaneous polynomial invariants for this motion.
    if sp.S.One in d:
        i = d.index(sp.S.One)
        at_zero = [sp.expand(v.subs(s, -x[i])) for v in moved]
        check(all(delta(v, x, d) == 0 for v in at_zero))
        result.update(slice=str(x[i]), invariants=named(at_zero))
    if proof:
        proof.motion(p, observed, s, sub, targets, sources)
    return item | {"flow": result}


def summarize(p, basis, keys, s, proof):
    brackets = []
    if basis:
        # For derivations D_A and D_B the matrix of their commutator is BA - AB.
        mat = sp.Matrix([list(a) for a in basis])
        cols = list(pivots(mat))
        inv = mat[:, cols].inv()
        for i, j in combinations(range(len(basis)), 2):
            a, b = basis[i], basis[j]
            row = sp.Matrix([list(b * a - a * b)])
            if not row.is_zero_matrix:
                v = row[:, cols] * inv
                check(v * mat == row)
                brackets.append({"pair": [i, j], "coefficients": list(map(str, v))})
    return {
        "dimension": len(basis),
        "generators": [describe(p, a, keys, s, proof) for a in basis],
        "brackets": brackets,
    }


def analyze(p, plans, proof):
    x = p.variables
    n = len(x)
    s = sp.Symbol("step")
    while s in x:
        s = sp.Symbol(str(s) + "_")

    def system(names):
        data = [v for k in names for v in equations(p.functions[k], x)]
        return sp.Matrix(data) if data else sp.zeros(0, n * (n + 1))

    basis = [field(v, n) for v in system(p.observations).nullspace()]
    check(len(basis) <= 24, "Слишком много независимых аффинных симметрий")
    base = (
        sp.Matrix.hstack(*(sp.Matrix(list(a)[: n * (n + 1)]) for a in basis))
        if basis
        else sp.zeros(n * (n + 1), 0)
    )
    constraints = {}
    for k in (*p.probes, *p.targets):
        mat = system([k]) * base
        constraints[k] = mat[list(pivots(mat.T)), :]

    def stack(keys):
        return sp.Matrix.vstack(sp.zeros(0, len(basis)), *(constraints[k] for k in keys))

    for plan in plans:
        a = stack(plan["add"])
        r = len(pivots(a))
        plan["motions"] = len(basis) - r
        plan["fixed"] = [k for k in p.targets if len(pivots(a.col_join(constraints[k]))) == r]

    def score(item):
        return -len(item["fixed"]), item["cost"]

    best = min(map(score, plans))
    optimal = [i for i, v in enumerate(plans) if score(v) == best]
    initial = summarize(p, basis, p.observations, s, proof)
    keep = [field(base * v, n) for v in stack(p.probes).nullspace()]
    full = (
        initial
        if len(keep) == len(basis)
        else summarize(p, keep, (*p.observations, *p.probes), s, proof)
    )
    return {"step": str(s), "initial": initial, "with_probes": full, "optimal": optimal}, basis
