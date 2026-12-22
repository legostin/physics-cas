"""Column generation for finite mixtures of positive quadratic responses.

Each sector has its own unrestricted real coupling vectors d. A measurement
is a sum of dᵀ A d, and total strength is the sum of squared Euclidean norms.
No discretization tolerance is used to validate the inequalities.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

import sympy as sp

from .bands import ONE, ZERO, dot, unit
from .contrast import Limit, pivot_game
from .responses import primitive

TOLERANCE = sp.Rational(1, 1000)


def squares(matrix):
    """Return an exact sum-of-squares factorization, or a negative direction."""
    if matrix.rows != matrix.cols or matrix != matrix.T:
        raise ValueError("Нужна симметричная матрица")
    n = matrix.rows
    basis = [sp.eye(n)[:, j] for j in range(n)]
    terms = []
    while basis:
        change = sp.Matrix.hstack(*basis)
        g = change.T * matrix * change
        i = min(range(len(basis)), key=lambda j: g[j, j])
        if g[i, i] < 0:
            return None, basis[i]
        i = max(range(len(basis)), key=lambda j: g[j, j])
        if not g[i, i]:
            for j, x in enumerate(basis):
                for k in range(j):
                    if g[j, k]:
                        return None, x - sp.sign(g[j, k]) * basis[k]
            break
        u = basis[i]
        terms.append((ONE / g[i, i], tuple(matrix * u)))
        basis = [x - u * (g[i, j] / g[i, i]) for j, x in enumerate(basis) if j != i]
    if sum((a * sp.Matrix(v) * sp.Matrix(v).T for a, v in terms), sp.zeros(n)) != matrix:
        raise ArithmeticError("Ошибка восстановления квадратичной формы")
    return terms, None


def value(matrix, v):
    col = sp.Matrix(v)
    return col.dot(matrix * col)


def _small(matrix, bad, preferred):
    # Integer directions keep the next exact simplex problem tractable.
    # An approximation is used only if it is itself a strict counterexample.
    if value(matrix, bad) >= 0:
        raise ArithmeticError("Не подтверждено нарушение оценки")
    for v in preferred:
        if value(matrix, v) < 0:
            return v
    # Move toward a most negative eigendirection. The row sum is an
    # upper spectral bound, so this power step damps positive components.
    original = bad
    radius = max(sum(map(abs, matrix.row(j))) for j in range(matrix.rows))
    step = sp.eye(matrix.rows) * radius - matrix
    for _ in range(8):
        bad = step * bad
    norm = max(map(abs, bad))
    for size in (4, 32, 256, 4096, 65536, 10**7):
        v = sp.Matrix([x.limit_denominator(size) for x in bad / norm])
        if value(matrix, v) < 0:
            return v
    return original


@dataclass(frozen=True)
class Mode:
    sector: str
    axis: tuple
    strength: sp.Rational

    def signal(self, matrix):
        return self.strength * value(matrix, self.axis) / dot(self.axis, self.axis)


@dataclass
class Result:
    status: str
    trace: list
    modes: tuple = ()
    # lower and upper bound the supremum of compatible strengths.
    lower: sp.Rational | None = None
    upper: sp.Rational | None = None
    prices: tuple = ()
    floor: sp.Rational | None = None
    certificates: dict | None = None
    integer_weights: tuple = ()


def weighted(matrices, prices):
    return sum(
        (p * m for p, m in zip(prices, matrices, strict=True) if p), sp.zeros(matrices[0].rows)
    )


def compact(result, forms, units, limit=128):
    """Seek small integer prices before row normalization, preserving the cap.

    Input has unit right sides. Prices need not sum to one outside the game.
    All rounded candidates must pass a fresh, full quadratic certificate.
    """
    if result.status != "BOUNDED" or any(x <= 0 for x in units):
        raise ValueError("Нужны доказанная граница и положительные единицы")
    raw = [w / u for w, u in zip(result.prices, units, strict=True)]
    peak = max(raw)
    for height in range(1, limit + 1):
        weights = tuple(sp.Integer(round(Q(height * x / peak))) for x in raw)
        prices = tuple(w * u for w, u in zip(weights, units, strict=True))
        rhs = sum(prices, ZERO)
        minimum = rhs / result.upper
        matrices = {key: weighted(seq, prices) for key, seq in forms.items()}
        if any(min(m.diagonal()) < minimum for m in matrices.values()):
            continue
        # Prefer a power of ten when there is room, then try the exact
        # floor required to preserve the old bound.
        for floor in [
            *(sp.Integer(10) ** k for k in range(6, -13, -1) if sp.Integer(10) ** k >= minimum),
            minimum,
        ]:
            if any(min(m.diagonal()) < floor for m in matrices.values()):
                continue
            factors = {}
            for key, m in matrices.items():
                terms, bad = squares(m - floor * sp.eye(m.rows))
                if bad is not None:
                    break
                factors[key] = terms
            else:
                return replace(
                    result,
                    prices=prices,
                    floor=floor,
                    upper=rhs / floor,
                    certificates=factors,
                    integer_weights=weights,
                )
    return result


def _game(columns):
    shift = max(Q(1), 1 - min(map(min, columns)))
    gap, dual, mix = pivot_game(columns, shift)
    # Verify both sides. The restricted optimum need not yet hold off grid.
    if (
        min(dual) < 0
        or min(mix) < 0
        or sum(dual) != 1
        or sum(mix) != 1
        or (
            min(dot(dual, col) for col in columns) != gap
            or max(dot(mix, row) for row in zip(*columns, strict=True)) != gap
        )
    ):
        raise ArithmeticError("Ошибка проверки решения конечной игры")
    return sp.Rational(gap), tuple(map(sp.Rational, dual)), tuple(map(sp.Rational, mix))


def solve(
    forms, bounds, *, window=None, preferred=None, steps=24, tolerance=TOLERANCE, target=None
):
    """Either bound total strength for unit right sides, or test a strength window.

    The adversary chooses one signed observation constraint. New modes are
    generated by refuting the dual lower bound on the entire unit sphere.
    """
    if (
        not forms
        or not bounds
        or not 0 < tolerance < 1
        or steps < 0
        or (target is not None and (target <= 0 or window is not None))
    ):
        raise ValueError("Проверьте задачу поиска взаимодействий")
    bounds = tuple(map(sp.Rational, bounds))
    if window is None:
        if any(b != 1 for b in bounds):
            raise ValueError("Для оценки максимума нужны единичные правые части")
        endpoints = (ONE,)
    else:
        lo, hi = map(sp.Rational, window)
        if not 0 <= lo <= hi:
            raise ValueError("Проверьте диапазон силы связи")
        endpoints = tuple(sorted({lo, hi}))
    offsets = bounds if window is not None else (ZERO,) * len(bounds)
    axes = []
    columns = []

    def add(sector, v):
        axis = tuple(map(sp.Integer, primitive(sp.Matrix(v))))
        direction = sp.Matrix(axis)
        norm = direction.dot(direction)
        values = [value(a, axis) / norm for a in forms[sector]]
        for t in endpoints:
            if (sector, axis, t) in axes or not t and any(not e[2] for e in axes):
                continue
            axes.append((sector, axis, t))
            columns.append(tuple(Q(t * x - b) for x, b in zip(values, offsets, strict=True)))
        return axis

    for sector, matrices in forms.items():
        if not matrices:
            raise ValueError("Нет матриц измерений")
        n = matrices[0].rows
        if (
            not n
            or len(matrices) != len(bounds)
            or any(
                a.shape != (n, n) or a != a.T or not all(x.is_Rational for x in a) for a in matrices
            )
        ):
            raise ValueError("Проверьте размер и коэффициенты квадратичных форм")
        for j in range(n):
            add(sector, unit(n, j))
    trace = []
    for step in range(steps + 1):
        try:
            gap, prices, mix = _game(columns)
        except Limit:
            return Result("UNRESOLVED", [*trace, {"reason": "simplex_limit"}])
        node = {"columns": len(columns), "gap": str(gap)}
        trace.append(node)
        mass = ONE if window is not None or gap <= 0 else ONE / gap
        modes = tuple(
            Mode(s, v, t * p * mass) for (s, v, t), p in zip(axes, mix, strict=True) if t * p
        )
        used = sum((m.strength for m in modes), ZERO)
        if window is not None and not lo <= used <= hi or window is None and used != mass:
            raise ArithmeticError("Ошибка нормировки модели")
        if gap <= 0:
            return Result("COMPATIBLE" if window is not None else "UNBOUNDED", trace, modes)
        if target is not None and mass > target:
            return Result("ABOVE_TARGET", trace, modes, mass)
        offset = dot(prices, offsets)
        if not any(endpoints):
            return Result("EXCLUDED", trace, prices=prices, floor=ZERO, certificates={})
        matrices = {s: weighted(seq, prices) for s, seq in forms.items()}
        # First try the sharp dual. Then allow a small gap, with an
        # explicit analytic certificate for the relaxed value as well.
        margins = (gap, gap * (ONE - tolerance) if window is None else gap / 2)
        if target is not None:
            margins = (gap, max(ONE / target, gap * (ONE - tolerance)), ONE / target)
        for margin in margins:
            floor = max((margin + offset) / t for t in endpoints if t)
            factors = {}
            for sector, m in matrices.items():
                test = m - sp.eye(m.rows) * floor
                terms, bad = squares(test)
                if bad is not None:
                    break
                factors[sector] = terms
            else:
                if window is not None:
                    if min(t * floor - offset for t in endpoints) <= 0:
                        raise ArithmeticError("Недостаточный зазор для исключения")
                    return Result(
                        "EXCLUDED", trace, prices=prices, floor=floor, certificates=factors
                    )
                return Result("BOUNDED", trace, modes, mass, ONE / floor, prices, floor, factors)
        if step == steps:
            node["reason"] = "direction_limit"
            return Result(
                "UNRESOLVED",
                trace,
                modes if window is None else (),
                mass if window is None else None,
            )
        candidate = _small(test, bad, (preferred or {}).get(sector, ()))
        count = len(columns)
        new_axis = add(sector, candidate)
        if len(columns) == count:
            raise ArithmeticError("Повтор уже проверенной связи")
        node["added"] = {"sector": sector, "axis": list(map(str, new_axis))}
