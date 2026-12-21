"""Exact identities and inverse problems for finite rational ansätze."""

from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import comb

import sympy as sp
from sympy.solvers.solveset import NonlinearError


class Unresolved(ValueError):
    """The requested operation lies outside the currently certified algebraic class."""


@dataclass(frozen=True)
class State:
    variables: tuple[sp.Symbol, ...]
    radius2: sp.Expr | None = None

    def __post_init__(self):
        if not self.variables or len(set(self.variables)) != len(self.variables):
            raise ValueError("Требуются разные переменные состояния")
        if self.radius2 is not None:
            axes = self.radius2.free_symbols
            if (
                len(axes) < 2
                or not axes <= set(self.variables)
                or self.radius2 != sum(q**2 for q in axes)
            ):
                raise ValueError("Радиус должен быть евклидовым по координатам состояния")

    def compact(self, expr):
        """Name the positive radius in output and certificates only."""

        def rename(value):
            if self.radius2 is None:
                return value
            radius = sp.Symbol("r")
            return value.xreplace(
                {
                    p: radius ** (2 * p.exp)
                    for p in value.atoms(sp.Pow)
                    if p.base == self.radius2 and p.exp.is_Rational
                }
                | {self.radius2: radius**2}
            )

        return min((rename(expr), rename(sp.factor(expr))), key=sp.count_ops)

    def polynomial(self, expr, unknowns=()):
        """Clear denominators on the regular locus, then reduce by r² - sum(x_i²)."""
        key = sp.Dummy("radius")
        variables = self.variables
        if self.radius2 is not None:
            expr = expr.xreplace(
                {
                    p: key**p.exp.p
                    for p in expr.atoms(sp.Pow)
                    if p.base == self.radius2 and p.exp.is_Rational and p.exp.q == 2
                }
            )
            variables = (key, *variables)
        numerator, denominator = sp.together(expr).as_numer_denom()
        if denominator.has(*unknowns):
            raise Unresolved("Искомый параметр в знаменателе")
        try:
            poly = sp.Poly(numerator, *variables, domain="EX")
            if self.radius2 is not None and poly.degree(key) >= 2:
                divisor = sp.Poly(key**2 - self.radius2, *variables, domain="EX")
                poly = poly.rem(divisor)
        except sp.PolynomialError as exc:
            raise Unresolved("Вне класса рациональных выражений с одним радиусом") from exc
        return poly

    def zero(self, expr):
        value = sp.cancel(expr)
        return value == 0 or self.polynomial(value).is_zero

    def matrix(self, residuals, unknowns):
        """Extract every state coefficient separately, leaving parameters symbolic."""
        equations = []
        for expr in residuals:
            reduced = sp.cancel(expr)
            if reduced != 0:
                equations.extend(self.polynomial(reduced, unknowns).coeffs())
        try:
            return sp.linear_eq_to_matrix(equations, unknowns)
        except NonlinearError as exc:
            raise Unresolved("Нелинейная система по искомым параметрам") from exc


@dataclass(frozen=True)
class Fit:
    status: str
    substitutions: dict
    free: tuple
    equations: int
    rank: int


def fit(state, residuals, unknowns):
    """Solve affine identities for constants at generic remaining parameter values."""
    if not unknowns or set(unknowns) & set(state.variables) or len(set(unknowns)) != len(unknowns):
        raise ValueError("Укажите независимые искомые параметры")
    residuals = tuple(residuals)
    A, b = state.matrix(residuals, unknowns)
    reduced, pivots = A.row_join(b).to_DM().rref()
    n = len(unknowns)
    if n in pivots:
        return Fit("INCONSISTENT_GENERIC", {}, (), A.rows, len(pivots) - 1)
    free = tuple(j for j in range(n) if j not in pivots)
    M = reduced.to_Matrix()
    sub = {
        unknowns[j]: sp.factor(M[i, n] - sum(M[i, k] * unknowns[k] for k in free))
        for i, j in enumerate(pivots)
    }
    if any(not state.zero(expr.xreplace(sub)) for expr in residuals):
        raise ArithmeticError("Подстановка не обращает исходные остатки в ноль")
    return Fit(
        "FAMILY" if free else "UNIQUE_GENERIC",
        sub,
        tuple(unknowns[k] for k in free),
        A.rows,
        len(pivots),
    )


@dataclass(frozen=True)
class Basis:
    size: int
    invariants: tuple
    independent: tuple


@dataclass(frozen=True)
class Flow:
    state: State
    rates: tuple

    def __post_init__(self):
        if len(self.state.variables) != len(self.rates):
            raise ValueError("Несовместимые переменные и правые части")

    def derivative(self, expr):
        return sum(rate * sp.diff(expr, q) for q, rate in zip(self.state.variables, self.rates))

    def discover(self, degree, extra=()):
        variables = self.state.variables
        if (
            type(degree) is not int
            or degree < 0
            or degree > 8
            or comb(len(variables) + degree, degree) + len(extra) > 1001
        ):
            raise ValueError("Используйте степень 0–8 и до 1000 функций в базисе")
        basis = [
            sp.prod(term)
            for d in range(1, degree + 1)
            for term in combinations_with_replacement(variables, d)
        ]
        basis.extend(extra)
        if not basis:
            raise ValueError("Пустой базис")
        cs = tuple(sp.Dummy(f"coef{i}") for i in range(len(basis)))
        ansatz = sum(c * expr for c, expr in zip(cs, basis))
        if extra:
            offset = sp.Dummy("offset")
            check, _ = self.state.matrix([ansatz + offset], (*cs, offset))
            if check.to_DM().rank() != len(basis) + 1:
                raise ValueError("Линейная зависимость в базисе с учётом констант")
        M, _ = self.state.matrix([self.derivative(ansatz)], cs)
        integrals = []
        for vector in M.to_DM().to_field().nullspace().to_Matrix().tolist():
            denominator = sp.lcm([sp.cancel(v).as_numer_denom()[1] for v in vector])
            scaled = [sp.cancel(v * denominator) for v in vector]
            content = sp.gcd_list(scaled)
            primitive = [sp.cancel(v / content) for v in scaled]
            expr = ansatz.xreplace(dict(zip(cs, primitive)))
            if not self.state.zero(self.derivative(expr)):
                raise ArithmeticError("Не прошла проверка производной")
            integrals.append(expr)
        selected, columns, rows = [], [], []
        for i, expr in enumerate(integrals, 1):
            row = [expr.diff(q) for q in variables]
            for j in range(len(variables)):
                if j not in columns:
                    minor = sp.Matrix(rows + [row])[:, columns + [j]].det(method="domain-ge")
                    if not self.state.zero(minor):
                        rows.append(row)
                        columns.append(j)
                        selected.append(i)
                        break
            if len(selected) >= len(variables) - 1 and any(
                not self.state.zero(r) for r in self.rates
            ):
                break
        return Basis(len(basis), tuple(integrals), tuple(selected))
