"""Discover polynomial interactions invisible on the entire aligned locus."""

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations_with_replacement, permutations
from math import comb

import sympy as sp
from sympy.polys.rings import ring

from .causality_symbol import check, names, strings
from .expressions import Expressions
from .uplift_system import dot


class InvariantTerms(Expressions):
    """Allow expanded determinant identities as inputs to subsequent searches."""

    max_length = 2048
    max_nodes = 1024
    max_weight = 1024


def labels(m):
    return tuple("abc"[:m])


def coordinates(m):
    ix = tuple(combinations_with_replacement(range(1, m + 1), 2))
    return tuple(sp.Symbol(f"{c}{i}{j}") for c in "xy" for i, j in ix) + (
        sp.symbols("p q") if m == 3 else ()
    )


def invariants(m, values):
    """Real and imaginary entries of FᵀF and, for three fields, det F, F=E+iB."""
    E = [values[k : k + 3] for k in range(0, 3 * m, 3)]
    B = [(values[k + 2], -values[k + 1], values[k]) for k in range(3 * m, 6 * m, 3)]
    ix = tuple(combinations_with_replacement(range(m), 2))
    real = [sum(E[i][k] * E[j][k] - B[i][k] * B[j][k] for k in range(3)) for i, j in ix]
    imag = [sum(E[i][k] * B[j][k] + B[i][k] * E[j][k] for k in range(3)) for i, j in ix]
    if m != 3:
        return (*real, *imag)
    p = q = 0
    for perm in permutations(range(3)):
        a, b, c = (E[i][j] for i, j in enumerate(perm))
        x, y, z = (B[i][j] for i, j in enumerate(perm))
        sign = 1 if perm in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
        p += sign * (a * b * c - x * y * c - x * b * z - a * y * z)
        q += sign * (x * b * c + a * y * c + a * b * z - x * y * z)
    return (*real, *imag, p, q)


def library(m, spec):
    xs = coordinates(m)
    if "terms" in spec:
        raw = spec["terms"]
        check(isinstance(raw, list) and 1 <= len(raw) <= 64)
        lang = InvariantTerms(xs)
        terms = lang.vector(raw)
        check(not lang.nonzero, "Нужны полиномы без переменных в знаменателе")
        weights = [3 if str(x) in ("p", "q") else 2 for x in xs]
        for term in terms:
            check(term != 0)
            for powers in sp.Poly(term, *xs, domain=sp.QQ).monoms():
                degree = dot(weights, powers)
                check(4 <= degree <= 10 and degree % 2 == 0, "Нужны чётные степени поля от 4 до 10")
        return xs, terms
    d = spec["degree"]
    check(type(d) is int and d in (4, 6, 8, 10))
    k = d // 2
    gram = xs[:-2] if m == 3 else xs
    check(comb(k + len(gram) - 1, k) <= 1500, "Слишком большой базис, используйте terms")

    def products(n):
        return tuple(sp.prod(v, start=sp.S.One) for v in combinations_with_replacement(gram, n))

    terms = products(k)
    if m == 3 and k >= 3:
        p, q = xs[-2:]
        terms += tuple((p**2 + q**2) * g for g in products(k - 3))
    return xs, terms


def evaluate(poly, values, one):
    result = 0 * one
    for powers, c in poly.terms():
        value = one * c
        for x, n in zip(values, powers, strict=True):
            if n:
                value *= x**n
        result += value
    return result


def restriction(xs, terms, axial, one):
    """Value and all Gram derivatives, evaluated as polynomial identities."""
    entries = {}
    rows = {}
    for j, term in enumerate(terms):
        poly = sp.Poly(term, *xs, domain=sp.QQ)
        for i, x in enumerate((None, *xs)):
            if x is not None and not poly.degree(x):
                continue
            item = evaluate(poly if x is None else poly.diff(x), axial, one)
            for monomial, val in item.items():
                row = rows.setdefault((i, monomial), len(rows))
                entries[row, j] = val
    return sp.SparseMatrix(len(rows), len(terms), entries)


def split(poly, transverse):
    levels = {}
    for powers, c in poly.items():
        k = sum(powers[i] for i in transverse)
        check(k >= 4 and k % 2 == 0)
        levels.setdefault(k, {})[powers] = c
    return {k: poly.ring.from_dict(d) for k, d in sorted(levels.items())}


def independent(series):
    """Column pivots without constructing a dense coefficient table."""
    basis = {}
    keep = []
    for j, levels in enumerate(series):
        work = {key: c for part in levels.values() for key, c in part.items()}
        while work:
            key = min(work)
            if key not in basis:
                basis[key] = work
                keep.append(j)
                break
            col = basis[key]
            weight = work[key] / col[key]
            for k, c in col.items():
                new = work.get(k, 0) - weight * c
                if new:
                    work[k] = new
                else:
                    work.pop(k, None)
    return keep


@dataclass(frozen=True)
class Space:
    m: int
    xs: tuple
    order: tuple
    modes: tuple
    coefficients: tuple
    report: dict

    def density(self, weights):
        return dot(weights, self.modes)

    @cached_property
    def by_support(self):
        # Suggested probes usually have only a few nonzero components.
        groups = {}
        for j, levels in enumerate(self.coefficients):
            for order, poly in levels.items():
                table = groups.setdefault(order, {})
                for powers, value in poly.items():
                    mask = sum(1 << i for i, k in enumerate(powers) if k)
                    table.setdefault(mask, []).append((j, powers, value))
        return groups

    def row(self, point, order, degree=None):
        mask = sum(1 << i for i, k in enumerate(point) if k)
        row = [sp.S.Zero] * len(self.modes)
        for support, terms in self.by_support.get(order, {}).items():
            if support & ~mask:
                continue
            for j, powers, c in terms:
                if degree is None or sum(powers) == degree:
                    value = sp.Rational(c)
                    for i, k in enumerate(powers):
                        if k:
                            value *= point[i] ** k
                    row[j] += value
        return tuple(row)


def discover(spec):
    m = spec["fields"]
    check(type(m) is int and 1 <= m <= 3)
    xs, terms = library(m, spec)
    order = tuple(names(3, labels(m)))
    R, *values = ring(",".join(order), sp.QQ)
    tr = [i for i, k in enumerate(order) if k[1:] not in ("1", "23")]
    axial = invariants(m, [v if i not in tr else R.zero for i, v in enumerate(values)])
    tab = restriction(xs, terms, axial, R.one)
    vectors = tab.nullspace()
    data = {
        "order": list(order),
        "terms": len(terms),
        "equations": tab.rows,
        "visible_rank": len(terms) - len(vectors),
    }
    full = invariants(m, values)
    cols = []
    for v in vectors:
        mode = sp.expand(dot(terms, v))
        pull = evaluate(sp.Poly(mode, *xs, domain=sp.QQ), full, R.one)
        cols.append(split(pull, tr))
    keep = independent(cols)
    modes = tuple(sp.factor(dot(terms, vectors[j])) for j in keep)
    series = tuple(cols[j] for j in keep)
    data.update(
        identities=len(vectors) - len(keep),
        hidden=len(keep),
        basis=strings(modes),
        orders=[list(d) for d in series],
    )
    return Space(m, xs, order, modes, series, data)


def unitary(m):
    """Lowest nonconstant invariant of G → Uᵀ G U after diagonal phases."""
    xs = coordinates(m)
    pairs = tuple(combinations_with_replacement(range(m), 2))
    index = {key: i for i, key in enumerate(pairs)}
    x = sp.Matrix(m, m, lambda i, j: xs[index[min(i, j), max(i, j)]])
    rows = []
    # Independent phases leave only |G_ij|² at this degree. Real rotations
    # act in exactly the same way on the two copies (real and imaginary).
    for a, b in pairs:
        if a == b:
            continue
        g = sp.zeros(m)
        g[a, b], g[b, a] = 1, -1
        dx = g.T * x + x * g
        cols = [sp.Poly(2 * x[i, j] * dx[i, j], *xs[: len(pairs)]).as_dict() for i, j in pairs]
        for key in sorted(set().union(*cols)):
            rows.append([col.get(key, 0) for col in cols])
    M = sp.Matrix(rows) if rows else sp.zeros(0, len(pairs))
    kernel = M.nullspace()
    check(len(kernel) == 1)
    w = kernel[0] / kernel[0][0]
    expr = sum(c * (xs[j] ** 2 + xs[len(pairs) + j] ** 2) for j, c in enumerate(w))
    return str(expr), {"phase_terms": len(pairs), "rank": M.rank(), "weights": strings(w)}
