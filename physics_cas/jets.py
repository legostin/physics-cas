"""Commuting total derivatives, Euler operators and polynomial current spaces."""

from dataclasses import dataclass
from itertools import combinations_with_replacement

import sympy as sp

from .identities import Unresolved, primitive_kernel


class Jets:
    """Symmetric partial derivatives through order three, with no explicit x dependence."""

    def __init__(self, axes, fields):
        self.axes = tuple(axes)
        self.fields = tuple(fields)
        if not 1 <= len(axes) <= 4 or not 1 <= len(fields) <= 16:
            raise ValueError("Нужны 1–4 координаты и 1–16 компонент поля")
        if any("_" in str(v) for v in (*axes, *fields)):
            raise ValueError("Знак _ отделяет индексы производных")
        self.level = {}
        self.shift = {}
        symbols = {(f, ()): f for f in fields}
        self.level[0] = self.fields
        for order in range(1, 4):
            level = []
            for f in fields:
                for key in combinations_with_replacement(range(len(axes)), order):
                    var = sp.Symbol("_".join([str(f), *(str(axes[i]) for i in key)]))
                    symbols[f, key] = var
                    level.append(var)
                    for i in set(key):
                        k = key.index(i)
                        self.shift[symbols[f, key[:k] + key[k + 1 :]], i] = var
            self.level[order] = tuple(level)
        self.variables = tuple(symbols.values())
        self.active = set(self.variables)

    def D(self, expr, i):
        if not 0 <= i < len(self.axes):
            raise ValueError("Неизвестное направление")
        value = sp.sympify(expr)
        try:
            return sum(
                (value.diff(x) * self.shift[x, i] for x in value.free_symbols & self.active),
                sp.S.Zero,
            )
        except KeyError as exc:
            raise Unresolved("Требуется производная выше третьего порядка") from exc

    def div(self, row):
        if len(row) != len(self.axes):
            raise ValueError("Поток должен содержать компоненту для каждой координаты")
        return sum(self.D(f, i) for i, f in enumerate(row))

    def euler(self, density):
        """L_u - D_i L_(u_i) for every field u."""
        return tuple(
            sp.expand(
                density.diff(u)
                - self.div([density.diff(self.shift[u, i]) for i in range(len(self.axes))])
            )
            for u in self.fields
        )

    def gauge(self, equations, generator):
        """Formal adjoint of R epsilon + S^i D_i epsilon applied to E(L)."""
        pairs = list(zip(equations, generator, strict=True))
        scalar = sum(r[0] * e for e, r in pairs)
        vector = tuple(sum(r[i + 1] * e for e, r in pairs) for i in range(len(self.axes)))
        return scalar, vector

    def translations(self, density):
        return tuple(
            tuple(
                sum(self.shift[f, j] * density.diff(self.shift[f, i]) for f in self.fields)
                - (density if i == j else 0)
                for i in range(len(self.axes))
            )
            for j in range(len(self.axes))
        )


def split(jets, expr):
    """Sparse exact comparison in the jets. Parameters are constant coefficients."""
    out = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        factors = sp.Mul.make_args(term)
        variables, coefficients = [], []
        for f in factors:
            (variables if f.free_symbols & jets.active else coefficients).append(f)
        name = sp.Mul(*variables)
        out[name] = out.get(name, sp.S.Zero) + sp.Mul(*coefficients)
    return {key: value for key, value in out.items() if value != 0}


def coefficient_matrix(jets, columns):
    # Each component gets its own rows, but all must use the same weights.
    indices, entries = {}, {}
    for j, col in enumerate(columns):
        for k, expr in enumerate(col):
            for power, coeff in split(jets, expr).items():
                row = indices.setdefault((k, power), len(indices))
                entries[row, j] = coeff
    return sp.SparseMatrix(len(indices), len(columns), entries), tuple(indices)


@dataclass(frozen=True)
class RankWitness:
    rows: tuple
    matrix: sp.Matrix
    pivots: tuple
    determinant: sp.Expr
    adjugate: sp.Matrix

    def report(self):
        return {
            "constraints": [
                {"component": i + 1, "monomial": str(m), "coefficients": list(map(str, row))}
                for (i, m), row in zip(self.rows, self.matrix.tolist(), strict=True)
            ],
            "pivot_columns": [i + 1 for i in self.pivots],
            "determinant": str(self.determinant),
            "exceptional_factors": [str(f) for f, _ in sp.factor_list(self.determinant)[1]],
        }


def rank_witness(M, indices):
    """Keep a small exact subsystem that forces every pivot coefficient.

    Prefer sparse, low-degree equations to avoid spurious exceptional parameters.
    Column order leaves early terms free if possible. No numerical rank test.
    """
    if not M.rows or M.cols > 20:
        return None

    def cost(i):
        terms = [v for v in M.row(i) if v != 0]
        return (len(terms), sum(sp.count_ops(v) + len(v.free_symbols) for v in terms), i)

    order = sorted(range(M.rows), key=cost)
    candidates = M[order, :]
    rows = tuple(order[i] for i in candidates.T.to_DM().rref()[1])
    R = M[list(rows), :]
    pivots = tuple(M.cols - 1 - i for i in R[:, ::-1].to_DM().rref()[1])
    square = R[:, pivots]
    det = sp.factor(square.det(method="domain-ge"))
    if det == 0:
        raise ArithmeticError("Нулевой минор в проверке ранга")
    adj = (det * square.inv(method="DM")).applyfunc(sp.cancel)
    if (adj * square - det * sp.eye(len(pivots))).applyfunc(sp.expand).is_zero_matrix is not True:
        raise ArithmeticError("Не подтверждено исключение коэффициентов")
    return RankWitness(tuple(indices[i] for i in rows), R, pivots, det, adj)


class Shell:
    """Eliminate independent second derivatives locally, without evolving a gauge system."""

    def __init__(self, jets, equations):
        A, _ = sp.linear_eq_to_matrix(equations, jets.level[2])
        if A.free_symbols & jets.active:
            raise Unresolved("Старшие коэффициенты уравнений зависят от полей")
        cols = A.to_DM().rref()[1]
        if len(cols) != len(equations):
            raise Unresolved("Уравнения по вторым производным не имеют полного строчного ранга")
        minor = A[:, cols]
        self.determinant = sp.factor(minor.det(method="domain-ge"))
        self.pivots = tuple(jets.level[2][i] for i in cols)
        self.inverse = minor.inv(method="DM")
        self.equations = equations

    def divide(self, expression):
        """Return r, q with expression = r + sum_a q_a E_a, r free of pivots."""
        slopes = sp.Matrix([[expression.diff(x) for x in self.pivots]])
        coefficients = tuple(slopes * self.inverse)
        residual = sp.expand(expression - dot(coefficients, self.equations))
        if self.determinant.free_symbols:
            coefficients = tuple(sp.cancel(c) for c in coefficients)
            residual = sp.cancel(residual)
        if residual.has(*self.pivots):
            raise Unresolved("Не удалось исключить старшие производные")
        return residual, coefficients


def dot(a, b):
    return sum((u * v for u, v in zip(a, b, strict=True)), sp.S.Zero)


def combine(weights, columns):
    return tuple(dot(weights, row) for row in zip(*columns, strict=True))


@dataclass(frozen=True)
class Balance:
    weights: tuple
    currents: tuple
    multipliers: tuple


def current_space(jets, equations, columns):
    """All constant-weight currents, modulo divergences vanishing off shell."""
    shell = Shell(jets, equations)
    raw = [tuple(sp.expand(jets.div(row)) for row in col) for col in columns]
    reduced = [tuple(shell.divide(e)[0] for e in col) for col in raw]
    # Work over the polynomial ring even when elimination uses a parameter
    # denominator. Its vanishing locus is recorded separately in the report.
    if shell.determinant.free_symbols:
        reduced = [tuple(sp.cancel(shell.determinant * r) for r in col) for col in reduced]
    M, keys = coefficient_matrix(jets, reduced)
    N, _ = coefficient_matrix(jets, raw)
    kernel = tuple(primitive_kernel(M))
    null = tuple(primitive_kernel(N))
    image = N * sp.Matrix(len(columns), len(kernel), lambda i, j: kernel[j][i])
    indices = image.to_DM().rref()[1]
    if len(indices) + len(null) != len(kernel):
        raise ArithmeticError("Неверная размерность пространства токов")
    found = []
    for j in indices:
        w = kernel[j]
        rows = tuple(combine(w, group) for group in zip(*columns, strict=True))
        qs = []
        for row in rows:
            div = jets.div(row)
            r, q = shell.divide(div)
            if r != 0 or sp.cancel(div - dot(q, equations)) != 0:
                raise ArithmeticError("Тождество локального баланса нарушено")
            qs.append(q)
        denominators = [sp.cancel(q).as_numer_denom()[1] for vec in qs for q in vec]
        if any(d.free_symbols for d in denominators):
            scale = sp.lcm(denominators)
            w = tuple(sp.cancel(scale * a) for a in w)
            rows = tuple(tuple(scale * a for a in row) for row in rows)
            qs = [tuple(sp.cancel(scale * q) for q in vec) for vec in qs]
        found.append(Balance(w, rows, tuple(qs)))
    return shell, M, null, tuple(found), rank_witness(M, keys)
