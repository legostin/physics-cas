"""Exact robust linear contrasts between two convex hulls of readout boxes.

Columns of a zero-sum game are sums of one vector from each side. A pricing
oracle can minimize an arbitrary linear functional without forming the product.
"""

from dataclasses import dataclass
from fractions import Fraction as Q


class Limit(ArithmeticError):
    """A search limit is not evidence of separation or overlap."""


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True) if x and y), Q(0))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def pivot_game(columns, shift):
    """Solve max sum x subject to (M+shift)x ≤ 1 and x ≥ 0.

    A positive shift of the payoff entries gives a feasible slack basis and a
    bounded optimum. Tableau prices of the slacks give the dual distribution.
    """
    n, m = len(columns), len(columns[0])
    rows = [
        [v + shift for v in row] + [Q(int(i == j)) for j in range(m)] + [Q(1)]
        for i, row in enumerate(zip(*columns, strict=True))
    ]
    gains = [Q(1)] * n + [Q(0)] * (m + 1)
    basis = list(range(n, n + m))
    for _ in range(4096):
        # Bland's rule for both entering and leaving variables.
        j = next((j for j, x in enumerate(gains[:-1]) if x > 0), None)
        if j is None:
            value = -gains[-1]
            if value <= 0:
                raise ArithmeticError("Пустое решение матричной игры")
            primal = [Q(0)] * n
            for k, row in zip(basis, rows, strict=True):
                if k < n:
                    primal[k] = row[-1] / value
            dual = tuple(-v / value for v in gains[n:-1])
            return 1 / value - shift, dual, tuple(primal)
        _, _, k = min((row[-1] / row[j], basis[i], i) for i, row in enumerate(rows) if row[j] > 0)
        div = rows[k][j]
        p = [v / div for v in rows[k]]
        for row in [*rows, gains]:
            c = row[j]
            if c and row is not rows[k]:
                for i, v in enumerate(p):
                    if v:
                        row[i] -= c * v
        rows[k] = p
        basis[k] = j
    raise Limit("Лимит шагов симплекс-метода")


@dataclass(frozen=True)
class Game:
    gap: Q
    prices: tuple
    mix: tuple
    columns: int


def minimax(left, right):
    """Certified saddle point for the full sum game using column generation."""
    if not left or not right or not left[0]:
        raise ValueError("Нужны непустые множества и измерения")
    low = min(
        min(a) + min(b)
        for a, b in zip(zip(*left, strict=True), zip(*right, strict=True), strict=True)
    )
    shift = max(Q(1), Q(1) - low)
    pairs = [(0, 0)]
    columns = [add(left[0], right[0])]
    for _ in range(512):
        gap, prices, probs = pivot_game(columns, shift)
        a, idx = min((dot(prices, v), i) for i, v in enumerate(left))
        b, jdx = min((dot(prices, v), i) for i, v in enumerate(right))
        if a + b < gap:
            if (idx, jdx) in pairs:
                raise ArithmeticError("Нарушена двойственная граница")
            pairs.append((idx, jdx))
            columns.append(add(left[idx], right[jdx]))
            continue
        # Check both certificates against the unrestricted problem.
        if (
            a + b != gap
            or min(prices) < 0
            or min(probs) < 0
            or sum(prices) != 1
            or sum(probs) != 1
            or max(dot(probs, row) for row in zip(*columns, strict=True)) != gap
        ):
            raise ArithmeticError("Не подтверждена седловая точка")
        mix = tuple((i, j, q) for (i, j), q in zip(pairs, probs, strict=True) if q)
        return Game(gap, prices, mix, len(columns))
    raise Limit("Лимит порождения столбцов")
