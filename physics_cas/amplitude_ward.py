"""Build the on-shell Ward map on raw contractions, without invariant building blocks."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb

import sympy as sp

S, U, A, B, C, D, W = VARIABLES = sp.symbols("s u a b c d w")
T = -S - U


def check(ok, message="Проверьте постановку задачи amplitude"):
    if not ok:
        raise ValueError(message)


def indices(j, h, weight):
    """(s,u,a,b,c,d,w) powers, with polarization degrees (j,h)."""
    for w in range(min(j, h) + 1):
        extra = weight - (j + h - 2 * w)
        if extra < 0 or extra % 2:
            continue
        n = extra // 2
        for a in range(j - w + 1):
            for c in range(h - w + 1):
                for s in range(n + 1):
                    yield s, n - s, a, j - w - a, c, h - w - c, w


def shift(p, source, dest):
    v = list(p)
    v[source] -= 1
    v[dest] += 1
    return tuple(v)


def swap(p):
    s, u, a, b, c, d, w = p
    return u, s, c, d, a, b, w


def equations(j, h, weight, pole=None, ratio=Q(1), bose=False):
    powers = tuple(indices(j, h, weight))
    lookup = {p: i for i, p in enumerate(powers)}
    rows = []
    ward = defaultdict(dict)
    # Infinitesimal e1 -> e1 + z*k and e2 -> e2 + z*l.
    rules = (
        ((2, 0, 1), (3, 0, -1), (3, 1, -1), (6, 5, 1)),
        ((4, 1, 1), (5, 0, -1), (5, 1, -1), (6, 3, 1)),
    )
    for i, p in enumerate(powers):
        s, u, a, _b, c, _d, _w = p
        if pole is not None:
            if not s:
                target = (-1) ** pole * comb(h, c) if a == j else 0
                rows.append(("s", {i: 1}, Q(target)))
            if not u:
                target = (-1) ** pole * comb(j, a) if c == h else 0
                rows.append(("u", {i: 1}, ratio * target))
        if bose and lookup[swap(p)] < i:
            rows.append(("cross", {i: 1, lookup[swap(p)]: -1}, Q(0)))
        for side, terms in enumerate(rules):
            for src, dest, sign in terms:
                if p[src]:
                    ward[side, shift(p, src, dest)][i] = sign * p[src]
    rows.extend((f"D{side + 1}", row, Q(0)) for (side, _), row in sorted(ward.items()))
    return powers, rows


def add(row, other, factor):
    for i, value in other.items():
        v = row.get(i, 0) + factor * value
        if v:
            row[i] = v
        else:
            row.pop(i, None)


@dataclass
class Solution:
    powers: tuple
    rows: list
    rank: int
    vectors: list
    conflict: dict | None

    def polynomials(self):
        monomials = [sp.prod(x**k for x, k in zip(VARIABLES, p, strict=True)) for p in self.powers]
        return [sp.Add(*(v * monomials[i] for i, v in row.items())) for row in self.vectors]

    def describe(self):
        info = {"columns": len(self.powers), "equations": len(self.rows)}
        if self.conflict:
            # Only the processed prefix contributes to the proof of impossibility.
            entries = []
            combined = {}
            target = Q(0)
            for i, w in sorted(self.conflict.items()):
                label, row, rhs = self.rows[i]
                add(combined, row, w)
                target += w * rhs
                entries.append(
                    [i, label, str(w), [[k, v] for k, v in sorted(row.items())], str(rhs)]
                )
            check(not combined and target == 1, "Некорректное исключение")
            return info | {"obstruction": entries}
        return info | {"rank": self.rank, "dimension": len(self.powers) - self.rank}


def solve(j, h, weight, pole=None, ratio=Q(1), bose=False):
    """Sparse rational echelon form. Retain a derivation only for independent rows."""
    powers, rows = equations(j, h, weight, pole, ratio, bose)
    basis = {}
    for i, (_, coeff, rhs) in enumerate(rows):
        row = dict(coeff)
        history = {i: Q(1)}
        while row:
            head = min(row)
            if head not in basis:
                f = Q(1) / row.pop(head)
                basis[head] = (
                    {k: v * f for k, v in row.items()},
                    rhs * f,
                    {k: v * f for k, v in history.items()},
                )
                break
            scale = -row.pop(head)
            prev, y, hist = basis[head]
            add(row, prev, scale)
            rhs += y * scale
            add(history, hist, scale)
        else:
            if rhs:
                return Solution(
                    powers, rows, len(basis), [], {k: v / rhs for k, v in history.items()}
                )

    free = sorted(set(range(len(powers))) - basis.keys())
    vectors = []
    for idx in [None, *free]:
        x = {} if idx is None else {idx: Q(1)}
        for i in sorted(basis, reverse=True):
            row, y, _ = basis[i]
            v = (y if idx is None else 0) - sum(a * x.get(k, 0) for k, a in row.items())
            if v:
                x[i] = v
        vectors.append(x)
    return Solution(powers, rows, len(basis), vectors, None)


def verify_basis(solution, origin, directions):
    """Check an alternative affine basis against all raw rows and the nullity."""
    check(not solution.conflict and len(directions) == len(solution.powers) - solution.rank)
    pos = {p: i for i, p in enumerate(solution.powers)}
    pivots = {}
    for idx, expr in enumerate([origin, *directions]):
        poly = sp.Poly(expr, *VARIABLES, domain=sp.QQ)
        row = {pos[k]: Q(v) for k, v in poly.as_dict().items()}
        for _, matrix, rhs in solution.rows:
            check(sum(a * row.get(i, 0) for i, a in matrix.items()) == (0 if idx else rhs))
        if not idx:
            continue
        while row:
            head = min(row)
            if head not in pivots:
                f = Q(1) / row.pop(head)
                pivots[head] = {k: v * f for k, v in row.items()}
                break
            add(row, pivots[head], -row.pop(head))
        else:
            raise ValueError("Зависимые направления")


def residues(j, h, r, ratio=Q(1), bose=False):
    return solve(j, h, j + h + 2 + 2 * r, r, ratio, bose)
