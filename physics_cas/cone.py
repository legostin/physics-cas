"""Exact finite master for column generation. Primal and dual are checked together."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .contrast import Limit, dot


class Unbounded(Limit):
    """The finite master has an improving ray."""


@dataclass(frozen=True)
class Solution:
    feasible: bool
    value: Q
    x: tuple
    prices: tuple


def maximize(columns, bounds, rewards, *, pivots=4096):
    """Maximize rewards·x with x ≥ 0 and Ax ≤ bounds, accepting signed data.

    An infeasible master returns Farkas prices. They apply to these columns
    only, until an independent pricing oracle certifies the rest of the cone.
    """
    return solve(columns, tuple(map(Q, bounds)), rewards, pivots=pivots)


def solve(columns, b, rewards, *, pivots=4096):
    """Rational tableaux with right sides in an ordered rational vector space.

    Only the last column and primal values may be non-rational. They are
    scaled by rationals and compared to one another or to zero, never divided
    by each other. This also permits exact formal logarithms of positive data.
    """
    c = tuple(map(Q, rewards))
    cols = [tuple(map(Q, v)) for v in columns]
    m, n = len(b), len(c)
    if not m or not n or len(cols) != n or any(len(v) != m for v in cols):
        raise ValueError("Несовместимые размеры линейной задачи")
    rows = [
        list(row) + [Q(int(i == j)) for j in range(m)] + [Q(-1), b[i]]
        for i, row in enumerate(zip(*cols, strict=True))
    ]
    aux = n + m
    basis = list(range(n, aux))

    def move(k, j, gains):
        nonlocal pivots
        if pivots <= 0:
            raise Limit("Исчерпан бюджет симплекс-метода")
        pivots -= 1
        div = rows[k][j]
        pivot = [v / div for v in rows[k]]
        changes = [(i, v) for i, v in enumerate(pivot) if v]
        for row in [*rows, gains]:
            factor = row[j]
            if factor and row is not rows[k]:
                for i, v in changes:
                    row[i] -= factor * v
        rows[k], basis[k] = pivot, j

    def optimize(gains):
        while True:
            j = next((j for j, x in enumerate(gains[:aux]) if x > 0), None)
            if j is None:
                return tuple(-v for v in gains[n:aux])
            candidates = [(r[-1] / r[j], basis[k], k) for k, r in enumerate(rows) if r[j] > 0]
            if not candidates:
                raise Unbounded("Неограниченная конечная задача")
            move(min(candidates)[2], j, gains)

    if min(b) < 0:
        # Relax all constraints by one shared nonnegative variable.
        phase = [Q(0)] * aux + [Q(-1), Q(0)]
        move(b.index(min(b)), aux, phase)
        prices = optimize(phase)
        if phase[-1] > 0:
            value = dot(prices, b)
            if min(prices) < 0 or value >= 0 or any(dot(prices, v) < 0 for v in cols):
                raise ArithmeticError("Не подтверждена несовместимость конечной задачи")
            return Solution(False, value, (), prices)
        if aux in basis:
            k = basis.index(aux)
            j = next(i for i, v in enumerate(rows[k][:aux]) if v)
            move(k, j, phase)

    gains = list(c) + [Q(0)] * (m + 2)
    for i, r in zip(basis, rows, strict=True):
        if gains[i]:
            gains = [x - gains[i] * y for x, y in zip(gains, r, strict=True)]
    prices = optimize(gains)
    x = [Q(0)] * n
    for j, r in zip(basis, rows, strict=True):
        if j < n:
            x[j] = r[-1]
    value = dot(c, x)
    if (
        min(x) < 0
        or min(prices) < 0
        or value != dot(prices, b)
        or any(dot(prices, v) < z for v, z in zip(cols, c, strict=True))
        or any(dot(x, r) > q for r, q in zip(zip(*cols, strict=True), b, strict=True))
    ):
        raise ArithmeticError("Не подтверждена оптимальность конечной задачи")
    return Solution(True, value, tuple(x), prices)
