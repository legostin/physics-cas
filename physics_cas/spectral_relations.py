"""Implicit polynomial identities of a parametric readout, before any observations."""

from itertools import combinations_with_replacement
from math import comb

import sympy as sp

from .expressions import Expressions, symbols
from .identities import primitive_kernel


def check(ok, message="Проверьте постановку задачи alignment"):
    if not ok:
        raise ValueError(message)


def polynomial_map(spec):
    check(isinstance(spec, dict) and spec.keys() == {"latent", "outputs", "degree"})
    names, outputs, degree = spec["latent"], spec["outputs"], spec["degree"]
    variables = symbols(names)
    check(isinstance(outputs, dict) and 1 <= len(names) <= 12 and 2 <= len(outputs) <= 10)
    keys = sorted(outputs)
    symbols(keys)
    check(not set(names).intersection(keys))
    check(type(degree) is int and 1 <= degree <= 5 and comb(len(keys) + degree, degree) <= 300)
    parser = Expressions(variables)
    polys = []
    for k in keys:
        expr = parser.parse(outputs[k])
        check(not parser.nonzero and expr.is_polynomial(*variables))
        check(max((int(v.exp) for v in expr.atoms(sp.Pow)), default=0) <= 8)
        p = sp.Poly(expr, *variables, domain=sp.QQ)
        check(p.total_degree() <= 8 and len(p.terms()) <= 12)
        polys.append(p)
    return keys, polys, degree


def record(poly, keys):
    return [[int(coeff), [keys[i] for i in word]] for word, coeff in sorted(poly.items()) if coeff]


def search(spec):
    """Compute the kernel through degree d and remove all lower-degree consequences.

    Rows in the coefficient matrix are monomials of the latent variables.
    Multiplying the previous kernel by 1 and each output spans the inherited
    relations at this step. Exact elimination also catches inhomogeneous laws.
    """
    keys, polys, degree = polynomial_map(spec)
    words = [()]
    columns = {(): polys[0].one}
    results = []
    previous = []
    for d in range(1, degree + 1):
        for term in combinations_with_replacement(range(len(keys)), d):
            col = columns[term[:-1]] * polys[term[-1]]
            check(len(col.terms()) <= 2048, "Слишком много членов после подстановки")
            columns[term] = col
            words.append(term)
        data = {}
        rows = {}
        for j, t in enumerate(words):
            for index, v in columns[t].terms():
                if v:
                    data[rows.setdefault(index, len(rows)), j] = v
        check(len(data) <= 50000)
        matrix = sp.SparseMatrix(len(rows), len(words), data)
        vectors = list(primitive_kernel(matrix))
        basis = []
        pivots = {}
        for vec in vectors:
            poly = {w: int(k) for w, k in zip(words, vec, strict=True) if k}
            check(poly and sum((columns[t] * v for t, v in poly.items()), polys[0].zero).is_zero)
            if poly[min(poly)] < 0:
                poly = {t: -k for t, k in poly.items()}
            basis.append(poly)

        def insert(poly, pivots=pivots):
            row = {w: sp.Rational(v) for w, v in poly.items()}
            while row:
                word = min(row)
                if word not in pivots:
                    pivots[word] = {w: v / row[word] for w, v in row.items()}
                    return True
                weight = row[word]
                for k, v in pivots[word].items():
                    x = row.get(k, 0) - weight * v
                    if x:
                        row[k] = x
                    else:
                        row.pop(k, None)
            return False

        for z in previous:
            insert(z)
            for i in range(len(keys)):
                insert({tuple(sorted((*w, i))): v for w, v in z.items()})
        inherited = len(pivots)
        new = [record(z, keys) for z in basis if insert(z)]
        check(len(pivots) == len(basis))
        results.append(
            {
                "degree": d,
                "monomials": len(words),
                "latent_terms": len(rows),
                "rank": len(words) - len(basis),
                "inherited": inherited,
                "new": new,
            }
        )
        previous = basis
    return results
