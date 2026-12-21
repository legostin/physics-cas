"""Closed rational polyhedra for measurement histories.

A row is (primitive integer normal, rational upper bound). The empty tuple is
the whole space, None is a provably empty intersection. Elimination keeps the
axis numbers fixed so different paths can share the same projected set.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm

from .contrast import Limit, dot


@dataclass
class Work:
    limit: int
    steps: int = 0

    def charge(self, count=1):
        if self.steps + count > self.limit:
            raise Limit("Исчерпан лимит проекций и пересечений")
        self.steps += count


def normalize(row, rhs):
    factor = lcm(*(x.denominator for x in row))
    ints = tuple(int(x * factor) for x in row)
    div = gcd(*ints) or 1
    return tuple(v // div for v in ints), Q(rhs) * factor / div


def simplify(rows):
    best = {}
    for row, rhs in rows:
        rhs = Q(rhs)
        if not any(row):
            if rhs < 0:
                return None
            continue
        if row not in best or rhs < best[row]:
            if best.get(tuple(-c for c in row), -rhs) < -rhs:
                return None
            best[row] = rhs
    return tuple(sorted(best.items()))


def eliminate(poly, j, work):
    """Fourier–Motzkin with direct substitution for an equality."""
    lo, hi, rest = [], [], []
    for row, rhs in poly:
        (hi if row[j] > 0 else lo if row[j] < 0 else rest).append((row, rhs))
    if not hi or not lo:
        return tuple(rest)
    negative = {tuple(-c for c in row): (row, rhs) for row, rhs in lo}
    for u in hi:
        v = negative.get(u[0])
        if v and v[1] == -u[1]:
            blocks = [([u], lo), (hi, [v])]
            break
    else:
        blocks = [(hi, lo)]
    work.charge(sum(len(a) * len(b) for a, b in blocks))

    def rows():
        yield from rest
        for upper, lower in blocks:
            for (p, x), (n, y) in product(upper, lower):
                d = gcd(p[j], n[j])
                a, b = -n[j] // d, p[j] // d
                row = tuple(a * s + b * t for s, t in zip(p, n, strict=True))
                div = gcd(*row) or 1
                yield tuple(v // div for v in row), (a * x + b * y) / div

    return simplify(rows())


def project(poly, indices, work, trace=None):
    todo = list(indices)
    while todo and poly:

        def cost(j, current=poly):
            return sum(row[j] > 0 for row, _ in current) * sum(row[j] < 0 for row, _ in current)

        j = min(todo, key=cost)
        todo.remove(j)
        if trace is not None:
            trace.append((poly, j))
        poly = eliminate(poly, j, work)
    return poly


def contains(poly, point):
    return poly is not None and all(dot(row, point) <= rhs for row, rhs in poly)


def extend(poly, point, j):
    """One point in a nonempty fibre, including zero-width fibres."""
    point = list(point)
    point[j] = Q(0)
    lower, upper = [], []
    for row, rhs in poly:
        if row[j]:
            (upper if row[j] > 0 else lower).append((rhs - dot(row, point)) / row[j])
    lo, hi = max(lower, default=None), min(upper, default=None)
    if lo is not None and hi is not None:
        point[j] = (lo + hi) / 2
    else:
        point[j] = lo or hi or Q(0)
    if not contains(poly, point):
        raise ArithmeticError("Не удалось восстановить точку проекции")
    return tuple(point)


def witness(poly, n, work):
    trace = []
    if project(poly, range(n), work, trace) is None:
        return None
    point = (Q(0),) * n
    for rows, j in reversed(trace):
        point = extend(rows, point, j)
    if not contains(poly, point):
        raise ArithmeticError("Проверка точки не прошла")
    return point


def union(pieces):
    """Remove duplicates and pieces contained by parallel inequalities."""
    kept = []
    for poly in sorted({p for p in pieces if p is not None}, key=lambda v: (len(v), v)):
        faces = dict(poly)
        if not any(all(r in faces and faces[r] <= b for r, b in q) for q in kept):
            kept.append(poly)
    return tuple(kept)


def intersect(a, b, axes, work):
    work.charge(len(a) * len(b))
    if a == ((),):
        return b
    if b == ((),):
        return a

    def pieces():
        for x, y in product(a, b):
            poly = simplify((*x, *y))
            if project(poly, axes, work) is not None:
                yield poly

    return union(pieces())
