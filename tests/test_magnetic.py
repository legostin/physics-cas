"""Regression and sign checks for the inverse magnetic problem."""

import json
import unittest
from pathlib import Path

import sympy as sp

from physics_cas.magnetic import (
    B,
    L,
    P,
    Q,
    QuadraticSymbol,
    compatible_fields,
    prolong,
    x,
    y,
)
from physics_cas.model import Model, m, vx, vy
from physics_cas.poisson import raw_bracket
from research.magnetic import R, a, b, c, d, general, pair, parabolic, run

ROOT = Path(__file__).resolve().parents[1]


class MagneticTests(unittest.TestCase):
    def test_sign_from_poisson(self):
        model = Model((sp.Integer(0), sp.Integer(0)), {}, 2, {})
        k = sp.Function("k")(x, y)
        s = sp.Function("s")(x, y)
        W = sp.Function("W")(x, y)
        leading = parabolic + general
        integral = (leading + k * P + s * Q).subs({P: vx, Q: vy})
        residual = raw_bracket(model, integral, (vx**2 + vy**2) / 2 + W, -B).subs(m, 1)
        poly = sp.Poly(residual, vx, vy)
        self.assertEqual(poly.total_degree(), 2)
        xx, yy, xy = QuadraticSymbol.from_polynomial(leading).strain(B)
        A, T, C = (
            leading.expand().coeff(P, 2),
            leading.expand().coeff(P, 1).coeff(Q, 1),
            leading.expand().coeff(Q, 2),
        )
        for monomial, expected in [
            (vx, s * B - 2 * A * W.diff(x) - T * W.diff(y)),
            (vy, -k * B - T * W.diff(x) - 2 * C * W.diff(y)),
            (vx**2, k.diff(x) - xx),
            (vy**2, s.diff(y) - yy),
            (vx * vy, k.diff(y) + s.diff(x) - xy),
            (1, -k * W.diff(x) - s * W.diff(y)),
        ]:
            self.assertEqual(sp.expand(poly.coeff_monomial(monomial) - expected), 0)

    def test_no_first_order_restriction_from_a_single_rotation(self):
        # An arbitrary radial field conserves a corrected angular momentum.
        symbol = QuadraticSymbol.from_polynomial(L**2)
        R = x * x + y * y
        self.assertEqual(sp.simplify(symbol.compatibility(sp.Function("F")(R))), 0)

    def test_reject_non_killing_and_dependent_basis(self):
        for bad in [P**3, P**2 + x, x * P**2]:
            with self.assertRaises(ValueError):
                QuadraticSymbol.from_polynomial(bad)
        for bad in [[1, x, 2 * x], [1, sp.sin(x)], [1, P], [1, 0.5 * x]]:
            with self.assertRaises(ValueError):
                compatible_fields(pair(P**2, P * Q), bad)

    def test_unseen_quadratic_field(self):
        # The basis is deliberately mixed. Recover the compatible combination.
        result = compatible_fields(pair(parabolic, P**2), [x**2 + x * y, y**2 - 5 * x * y])
        self.assertEqual(len(result), 1)
        self.assertEqual(sp.expand(result[0] - (5 * x * x + y * y)), 0)

    def test_residual_of_prolongation(self):
        state = pair(parabolic, L**2 + L * P)
        field = 1 / (x**2 + y**2)
        J = sp.Matrix([sp.diff(field, x, i - j, y, j) for i in range(1, 6) for j in range(i + 1)])
        M = prolong(state, 5)
        self.assertEqual(M.shape, (20, 20))
        self.assertTrue(all(sp.cancel(t) == 0 for t in M * J))
        self.assertFalse(
            all(sp.cancel(t) == 0 for t in prolong(pair(parabolic, L**2 + P**2), 5) * J)
        )

    def test_parabolic_reductions(self):
        first, second = [q.compatibility() for q in pair(parabolic, general)]
        U = B.diff(x, 2) - B.diff(y, 2)
        reduced = (
            (b + d * x) * U
            + 2 * (d * y - 2 * a - c * R) * B.diff(x, y)
            + 4 * (d - 2 * c * y) * B.diff(x)
        )
        self.assertEqual(sp.expand(second - 2 * c * x * first - reduced), 0)
        pp = second.subs({a: 0, b: 0, c: 0, d: 1})
        self.assertEqual(
            sp.expand(-y * first + x * pp - (R * B).diff(x, 2) + (R * B).diff(y, 2)), 0
        )
        self.assertEqual(sp.expand(x * first + y * pp - 2 * (R * B).diff(x, y)), 0)
        F = sp.Function("F")(x)
        substituted = F / (R + 2 * a)
        identity = (
            -y * (substituted.diff(x, 2) - substituted.diff(y, 2))
            + 2 * x * substituted.diff(x, y)
            + 6 * substituted.diff(y)
        )
        target = -y * ((R + 2 * a) ** 2 * F.diff(x, 2) + (4 * R + 24 * a) * F) / (R + 2 * a) ** 3
        self.assertEqual(sp.cancel(identity - target), 0)

    def test_cartesian_reduction(self):
        F, G = sp.Function("F")(x), sp.Function("G")(y)
        polar = QuadraticSymbol.from_polynomial(L**2 + b * P * Q)
        derivative = polar.compatibility(F + G).diff(x, y)
        target = -2 * (x * F.diff(x, 3) + 5 * F.diff(x, 2) - y * G.diff(y, 3) - 5 * G.diff(y, 2))
        self.assertEqual(sp.expand(derivative - target), 0)
        h, z, u, v, w, t = sp.symbols("h z u v w t")
        field = t + w * R + h / x**3 + z / y**3 + u * x + v * y
        self.assertEqual(
            sp.cancel(
                polar.compatibility(field) - 12 * b * (h / x**5 - z / y**5) + 8 * u * y - 8 * v * x
            ),
            0,
        )

    def test_uniform_field_converse(self):
        model = Model((sp.Integer(0), sp.Integer(0)), {}, 2, {})
        H = (vx**2 + vy**2) / 2
        conserved = (vx + B * y, vy - B * x)
        fixed = sp.Symbol("B0")
        first, second = (expr.subs(B, fixed) for expr in conserved)
        for expr in (first, second):
            self.assertEqual(sp.simplify(raw_bracket(model, expr, H, -fixed).subs(m, 1)), 0)
        jac = sp.Matrix([first, second, H]).jacobian([x, y, vx, vy])
        self.assertEqual([jac[:, [0, 1, k]].det() for k in [2, 3]], [fixed**2 * vx, fixed**2 * vy])

    def test_published_computations(self):
        data = run()
        self.assertEqual(data["matched_integer_coefficients"], [786, 246, 267, 0])
        self.assertEqual(data, json.loads((ROOT / "reports/magnetic.json").read_text()))
