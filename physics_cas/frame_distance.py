"""Algebraicity test for the primitive of the square root of a rational metric."""

from dataclasses import dataclass

import sympy as sp


@dataclass(frozen=True)
class Primitive:
    denominator: object
    matrix: object
    target: object
    solution: object | None
    witness: tuple

    @property
    def algebraic(self):
        return self.solution is not None

    def describe(self):
        return {
            "algebraic": self.algebraic,
            "factor": str(self.solution) if self.algebraic else None,
            "denominator": str(self.denominator),
            "max_numerator_degree": self.matrix.cols - 1,
            "matrix": [list(map(str, row)) for row in self.matrix.tolist()],
            "target": list(map(str, self.target)),
            "dual_certificate": list(map(str, self.witness)),
        }


def primitive(metric, x):
    """Decide whether ds/dx = sqrt(J) admits an algebraic local primitive.

    If s is algebraic then s/sqrt(J) solves 2 J R' + J' R = 2 J.
    Averaging its conjugates gives a rational solution. Only even zeros of J
    can host poles of R. A similar leading-term test bounds growth at infinity.
    """
    metric = sp.cancel(metric)
    a, b = metric.as_numer_denom()
    if a == 0:
        raise ValueError("Нулевая метрика поля")
    denominator = sp.prod(
        (f ** (m // 2) for f, m in sp.factor_list(a, x)[1] if m % 2 == 0), start=sp.S.One
    )
    bound = int(sp.degree(denominator, x) + max(1, (sp.degree(b, x) - sp.degree(a, x)) // 2))
    first = 2 * a * b * denominator
    zero = (a.diff(x) * b - a * b.diff(x)) * denominator - 2 * a * b * denominator.diff(x)
    columns = [
        sp.Poly(first * (x**k).diff(x) + zero * x**k, x, domain=sp.QQ) for k in range(bound + 1)
    ]
    rhs = sp.Poly(2 * a * b * denominator**2, x, domain=sp.QQ)
    size = max(p.degree() for p in [*columns, rhs]) + 1
    matrix = sp.Matrix([[p.nth(i) for p in columns] for i in range(size)])
    target = sp.Matrix([rhs.nth(i) for i in range(size)])
    reduced, pivots = matrix.row_join(target).rref()
    if matrix.cols in pivots:
        for v in matrix.T.nullspace():
            d = v.dot(target)
            if d:
                v = v / d
                if any(matrix.T * v) or v.dot(target) != 1:
                    raise ArithmeticError("Не подтверждена несовместимость")
                return Primitive(denominator, matrix, target, None, tuple(v))
        raise ArithmeticError("Не найден сертификат несовместимости")
    # Free coefficients may be set to zero: two primitives differ by a constant.
    p = sum(reduced[i, -1] * x**k for i, k in enumerate(pivots))
    factor = sp.cancel(p / denominator)
    if sp.cancel(2 * metric * factor.diff(x) + metric.diff(x) * factor - 2 * metric) != 0:
        raise ArithmeticError("Первообразная не прошла проверку")
    return Primitive(denominator, matrix, target, factor, ())
