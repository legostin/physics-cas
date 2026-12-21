"""Inverse search for planar magnetic fields from quadratic leading symbols.

Unit mass. The covariant momenta P, Q obey {P,Q} = -B, so beta in
physics_cas.poisson equals -B. All compatibility tests are necessary only.
"""

from dataclasses import dataclass
from itertools import product

import sympy as sp

from .model import x, y

P, Q = sp.symbols("P Q")
L = x * Q - y * P
B = sp.Function("B")(x, y)


@dataclass(frozen=True)
class QuadraticSymbol:
    """Homogeneous quadratic Killing tensor modulo a constant multiple of P²+Q²."""

    cross: sp.Expr
    difference: sp.Expr

    @classmethod
    def from_polynomial(cls, leading):
        polynomial = sp.Poly(leading, P, Q)
        if polynomial.as_expr().has(sp.Float, sp.nan, sp.zoo, sp.oo, -sp.oo):
            raise ValueError("Expected exact finite coefficients")
        if any(i + j != 2 for i, j in polynomial.monoms()):
            raise ValueError("Expected a homogeneous quadratic in P, Q")
        if sp.expand(P * sp.diff(leading, x) + Q * sp.diff(leading, y)) != 0:
            raise ValueError("The leading term fails the Killing tensor equation")
        coeff = polynomial.coeff_monomial
        return cls(coeff(P * Q), coeff(P**2) - coeff(Q**2))

    def strain(self, field):
        """Required values of u_x, v_y, u_y + v_x for the linear part uP+vQ."""
        cross = self.cross * field
        return -cross, cross, 2 * self.difference * field

    def compatibility(self, field=B):
        """Eliminate u,v by commuting mixed partials of their symmetric gradient."""
        xx, yy, xy = self.strain(field)
        return sp.expand(sp.diff(xx, y, 2) + sp.diff(yy, x, 2) - sp.diff(xy, x, y))


def prolong(symbols, order):
    """Differentiate the compatibility PDEs to form a matrix on derivatives of B.

    Rows use increasing total order, then increasing y order, then input order.
    Columns start with B_x, B_y and use the same derivative ordering.
    """
    if order < 2 or not symbols:
        raise ValueError("Need leading symbols and a derivative order of at least two")
    operators = [symbol.compatibility() for symbol in symbols]
    rows = [
        sp.diff(op, x, n - j, y, j)
        for n in range(order - 1)
        for j in range(n + 1)
        for op in operators
    ]
    derivatives = [sp.diff(B, x, n - j, y, j) for n in range(1, order + 1) for j in range(n + 1)]
    matrix, rhs = sp.linear_eq_to_matrix(rows, derivatives)
    if not rhs.is_zero_matrix or matrix.has(B):
        raise ValueError("Uneliminated dependence on the unknown field")
    return matrix


def compatible_fields(symbols, basis):
    """Solve the linear compatibility equations in a finite rational-function span.

    All parameters other than x,y are generic. A surviving field still has to
    satisfy the lower-order determining equations and functional independence.
    """
    if not symbols or not basis:
        raise ValueError("Expected a nonempty collection of symbols and trial fields")
    coefficients = [sp.Dummy() for _ in basis]
    trial = sum(c * f for c, f in zip(coefficients, basis))
    if trial.has(P, Q, sp.Float, sp.nan, sp.zoo, sp.oo, -sp.oo):
        raise ValueError("Expected exact finite fields independent of momenta")
    if not trial.is_rational_function(x, y):
        raise ValueError("Trial fields must be rational functions of x,y")

    def constraints(expr):
        numerator = sp.together(expr).as_numer_denom()[0]
        return sp.Poly(numerator, x, y).coeffs()

    def matrix(equations):
        return sp.linear_eq_to_matrix(equations, coefficients)[0]

    if matrix(constraints(trial)).rank() != len(basis):
        raise ValueError("Linearly dependent trial fields")
    conditions = [c for s in symbols for c in constraints(s.compatibility(trial))]
    solutions = matrix(conditions).nullspace()
    fields = [sp.factor(trial.xreplace(dict(zip(coefficients, vector)))) for vector in solutions]
    if any(sp.cancel(s.compatibility(f)) != 0 for s, f in product(symbols, fields)):
        raise ArithmeticError("A proposed field failed substitution")
    return fields
