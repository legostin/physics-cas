"""Find short identities between ratios of linear forms by eliminating the states."""

from fractions import Fraction as Q
from itertools import chain, combinations, product
from math import comb, prod

import sympy as sp

from .coherence_rank import pivots
from .levels_models import check
from .responses import primitive


def determinant(rows):
    """A square minor in a basis of the span of all numerator/denominator rows."""
    table = sp.Matrix([row for r in rows for row in (r.top, r.bottom)])
    cols = pivots(table)
    n = len(rows)
    if len(cols) != n:
        return None
    ys = sp.symbols("y:" + str(n))
    matrix = sp.Matrix(
        [[table[2 * i, j] - ys[i] * table[2 * i + 1, j] for j in cols] for i in range(n)]
    )
    poly = sp.Poly(matrix.det(method="domain-ge"), *ys, domain=sp.QQ)
    if poly.is_zero:
        return None
    terms = sorted(poly.terms(), key=lambda item: (sum(item[0]), tuple(-x for x in item[0])))
    weights = primitive(sp.Matrix([c for _, c in terms]))
    result = []
    for (exp, _), w in zip(terms, weights, strict=True):
        check(max(exp) <= 1)
        result.append((w, tuple(i for i, x in enumerate(exp) if x)))
    return result


def evaluate(terms, values, isolate=None):
    """Return c,d with the polynomial equal to c + d * isolated reading."""
    c = d = Q(0)
    for weight, names in terms:
        v = int(weight) * prod(values[k] for k in names if k != isolate)
        if isolate in names:
            d += v
        else:
            c += v
    return c, d


def box(law, bands):
    """Multi-affinity makes vertex bounds exact on the independent input box."""
    absent = [k for k in law["keys"] if k not in bands]
    if len(absent) > 1:
        return None
    target = absent[0] if absent else None
    keys = [k for k in law["keys"] if k != target]
    values = [bands[k] for k in keys]
    samples = [
        evaluate(law["terms"], dict(zip(keys, x, strict=True)), target) for x in product(*values)
    ]

    def extent(vals):
        v = list(vals)
        return [str(min(v)), str(max(v))]

    if target is None:
        lo, hi = extent(c for c, _ in samples)
        return {"residual": [lo, hi], "excludes": not Q(lo) <= 0 <= Q(hi)}
    lo, hi = extent(d for _, d in samples)
    out = {"target": target, "denominator": [lo, hi]}
    if not Q(lo) <= 0 <= Q(hi):
        out["range"] = extent(-c / d for c, d in samples)
    return out


def discover(p, proof):
    limit = min(p.order, len(p.forms), len(p.states))
    n = len(p.observed)
    count = sum(
        comb(len(p.forms), m) if p.joint_laws else comb(n, m) + len(p.targets) * comb(n, m - 1)
        for m in range(1, limit + 1)
    )
    check(count <= 6000, "Оставьте меньше показаний или уменьшите order")
    laws = []
    found = []
    for m in range(1, limit + 1):
        candidates = (
            combinations(p.forms, m)
            if p.joint_laws
            else chain(
                combinations(p.observed, m),
                (
                    tuple(sorted((*known, k)))
                    for known in combinations(p.observed, m - 1)
                    for k in p.targets
                ),
            )
        )
        for keys in sorted(candidates):
            support = set(keys)
            if any(k <= support for k in found):
                continue
            rows = [p.forms[k] for k in keys]
            terms = determinant(rows)
            if terms is None:
                continue
            found.append(support)
            check(len(found) <= 256, "Больше 256 связей, уменьшите order")
            law = {
                "keys": list(keys),
                "terms": [[str(w), [keys[i] for i in indices]] for w, indices in terms],
            }
            if proof:
                proof.identity(rows, terms)
            for field, data in [("initial", p.observed), ("after", p.observed | p.opened)]:
                if field == "after" and not p.opened:
                    continue
                result = box(law, data)
                if result:
                    law[field] = result
            laws.append(law)
    return laws
