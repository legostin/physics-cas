"""Exact projections of finite rational two-sided observations.

Each bound comes with both an attaining point and a nonnegative combination
of input inequalities. Inconsistency and invisible directions have certificates too.
"""

from dataclasses import dataclass
from functools import cached_property
from itertools import product

import sympy as sp

from .identities import Unresolved

ZERO = sp.S.Zero
ONE = sp.S.One


def rational(value):
    if type(value) is int:
        return sp.Integer(value)
    if isinstance(value, sp.Rational):
        return value
    raise ValueError("Требуются точные рациональные числа")


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), ZERO)


def unit(n, j):
    return tuple(sp.Integer(i == j) for i in range(n))


def scale(a, q):
    return tuple(q * x for x in a)


@dataclass(frozen=True)
class Band:
    row: tuple
    lo: sp.Rational
    hi: sp.Rational

    def __post_init__(self):
        object.__setattr__(self, "row", tuple(map(rational, self.row)))
        object.__setattr__(self, "lo", rational(self.lo))
        object.__setattr__(self, "hi", rational(self.hi))
        if self.lo > self.hi:
            raise ValueError("Перепутаны границы наблюдения")


@dataclass(frozen=True)
class Halfspace:
    row: tuple
    rhs: sp.Rational
    weights: tuple

    def times(self, factor):
        return Halfspace(scale(self.row, factor), self.rhs * factor, scale(self.weights, factor))

    def __add__(self, other):
        def add(a, b):
            return tuple(x + y for x, y in zip(a, b, strict=True))

        return Halfspace(
            add(self.row, other.row), self.rhs + other.rhs, add(self.weights, other.weights)
        )


def _reduce(rows):
    """For parallel halfspaces keep just the tightest one."""
    best = {}
    for h in rows:
        pivot = next((x for x in h.row if x), None)
        if pivot is None:
            if h.rhs < 0:
                return (h.times(-ONE / h.rhs),)
            continue
        h = h.times(ONE / abs(pivot))
        if h.row not in best or h.rhs < best[h.row].rhs:
            best[h.row] = h
    return tuple(best.values())


def _eliminate(rows, j):
    positive, negative = [], []
    for h in rows:
        if h.row[j] > 0:
            positive.append(h.times(ONE / h.row[j]))
        elif h.row[j] < 0:
            negative.append(h.times(-ONE / h.row[j]))
        else:
            yield h
    # An equality allows direct substitution with only linearly many pairs.
    by_normal = {h.row: h for h in negative}
    for p in positive:
        n = by_normal.get(scale(p.row, -ONE))
        if n is not None and p.rhs == -n.rhs:
            for other in positive:
                if other is not p:
                    yield other + n
            for other in negative:
                if other is not n:
                    yield other + p
            return
    if len(positive) * len(negative) > 20000:
        raise Unresolved("Слишком много пар при точном исключении переменной")
    for p, n in product(positive, negative):
        yield p + n


def _project(rows, size):
    """Eliminate the first size variables, recording a path back to a point."""
    history = []
    rows = _reduce(rows)
    pending = list(range(size))
    while pending and rows and any(rows[0].row):

        def cost(j, rows=rows):
            return sum(1 for h in rows if h.row[j] > 0) * sum(1 for h in rows if h.row[j] < 0)

        j = min(pending, key=cost)
        pending.remove(j)
        history.append((j, rows))
        rows = _reduce(_eliminate(rows, j))
    return rows, history


def _backsolve(size, history, tail=()):
    x = [ZERO] * size + list(tail)
    for j, rows in reversed(history):
        lo, hi = [], []
        for h in rows:
            if h.row[j]:
                bound = (h.rhs - dot(h.row, x)) / h.row[j]
                (hi if h.row[j] > 0 else lo).append(bound)
        x[j] = max(lo) if lo else min(hi, default=ZERO)
    return tuple(x[:size])


@dataclass(frozen=True)
class Endpoint:
    value: sp.Rational
    point: tuple
    weights: tuple


@dataclass(frozen=True)
class Interval:
    lo: Endpoint
    hi: Endpoint


@dataclass(frozen=True)
class Unbounded:
    """Moving along this direction by t increases the prediction by exactly t."""

    direction: tuple


class Region:
    """Closed bands with optional one-sided cuts (row, rhs) for row·x ≤ rhs."""

    def __init__(self, size, bands, *, cuts=()):
        self.size = size
        self.bands = tuple(bands)
        faces = []
        for b in self.bands:
            faces.extend(((scale(b.row, -ONE), -b.lo), (b.row, b.hi)))
        faces.extend((tuple(map(rational, row)), rational(rhs)) for row, rhs in cuts)
        if size < 0 or any(len(row) != size for row, _ in faces):
            raise ValueError("Неверная размерность ограничений")
        self.rows = tuple(
            Halfspace(row, rhs, unit(len(faces), i)) for i, (row, rhs) in enumerate(faces)
        )
        residual, history = _project(self.rows, size)
        self.contradiction = None
        self.point = None
        if residual:
            self.contradiction = residual[0].weights
            self.check_dual(self.contradiction, (ZERO,) * size, -ONE)
        else:
            self.point = _backsolve(size, history)
            self.check_point(self.point)

    @cached_property
    def kernel(self):
        normals = [b.row for b in self.bands] + [h.row for h in self.rows[2 * len(self.bands) :]]
        matrix = sp.Matrix(len(normals), self.size, lambda i, j: normals[i][j])
        return tuple(tuple(v) for v in matrix.nullspace())

    def check_point(self, point):
        if len(point) != self.size or any(dot(h.row, point) > h.rhs for h in self.rows):
            raise ArithmeticError("Неверный свидетель совместимости")

    def check_dual(self, weights, target, rhs):
        if len(weights) != len(self.rows) or any(w < 0 for w in weights):
            raise ArithmeticError("Неверные веса неравенств")
        lhs = tuple(dot(weights, (h.row[j] for h in self.rows)) for j in range(self.size))
        if lhs != target or dot(weights, (h.rhs for h in self.rows)) != rhs:
            raise ArithmeticError("Сумма неравенств не даёт заявленную границу")

    def project(self, direction):
        """Exact finite range or a free line. Other infinite cases raise Unresolved."""
        direction = tuple(map(rational, direction))
        if self.point is None or len(direction) != self.size:
            raise ValueError("Нужны непустая область и направление подходящей размерности")
        for v in self.kernel:
            d = dot(direction, v)
            if d:
                ray = scale(v, ONE / d)
                if dot(direction, ray) != 1 or any(dot(h.row, ray) for h in self.rows):
                    raise ArithmeticError("Неверное свободное направление")
                return Unbounded(ray)

        edges = self.finite_edges(direction)
        if set(edges) != {-1, 1}:
            if len(self.rows) > 2 * len(self.bands):
                raise Unresolved("Неограниченная проекция без свободной прямой")
            raise ArithmeticError("Не удалось получить конечные границы")
        return Interval(edges[-1], edges[1])

    def finite_edges(self, direction):
        """All finite endpoints on a closed polyhedron, keyed by -1 and +1."""
        direction = tuple(map(rational, direction))
        if self.point is None or len(direction) != self.size:
            raise ValueError("Нужны непустая область и направление подходящей размерности")
        # Introduce t = direction · x. Only original rows contribute to the dual.
        rows = [Halfspace(h.row + (ZERO,), h.rhs, h.weights) for h in self.rows]
        link = Halfspace(direction + (-ONE,), ZERO, (ZERO,) * len(rows))
        residual, history = _project([*rows, link, link.times(-ONE)], self.size)
        edges = {}
        for h in residual:
            sign = h.row[-1]
            value = sign * h.rhs
            point = _backsolve(self.size, history, (value,))
            self.check_point(point)
            self.check_dual(h.weights, scale(direction, sign), h.rhs)
            if dot(direction, point) != value:
                raise ArithmeticError("Точка не достигает границы")
            edges[sign] = Endpoint(value, point, h.weights)
        return edges


def variable_error_bounds(region, objective):
    """Project onto (objective, error) with the final band replaced by ±2 error.

    For each nonnegative error the zero difference must be feasible, as it
    is for two copies of one admissible region. Return all upper faces.
    """
    if len(region.rows) != 2 * len(region.bands):
        raise ValueError("Переменная ошибка поддержана только для двусторонних полос")
    rows = []
    for i, h in enumerate(region.rows):
        varies = i >= len(region.rows) - 2
        rows.append(
            Halfspace(
                h.row + (ZERO, -2 * ONE if varies else ZERO), ZERO if varies else h.rhs, h.weights
            )
        )
    link = Halfspace(objective + (-ONE, ZERO), ZERO, (ZERO,) * len(rows))
    residual, _ = _project([*rows, link, link.times(-ONE)], region.size)
    for h in residual:
        if h.row[-2] != ONE:
            continue
        slope = -h.row[-1]
        if slope < 0 or h.rhs < 0 or slope != 2 * sum(h.weights[-2:]):
            raise ArithmeticError("Некорректная зависимость от точности измерений")
        region.check_dual(h.weights, objective, h.rhs + slope * region.bands[-1].hi / 2)
        yield slope, h.rhs
