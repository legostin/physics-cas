import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

from physics_cas.__main__ import main
from physics_cas.discover import discover, residual
from physics_cas.lean import AXIOMS, audit, generate
from physics_cas.model import (
    ENERGY,
    MASS,
    VELOCITY,
    Dimension,
    Model,
    m,
    parse_force,
    read_model,
    v,
    x,
)

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
k, lam = sp.symbols("k lam")


class DiscoveryTests(unittest.TestCase):
    def setUp(self):
        self.model = read_model(EXAMPLES / "duffing.toml")

    def test_inference_and_search(self):
        self.assertEqual(self.model.parameters[lam], Dimension(1, -2, -2))
        result = discover(self.model)
        self.assertEqual((result.monomials, result.nullity), (14, 1))
        self.assertEqual(result.invariants, (2 * m * v**2 + 2 * k * x**2 + lam * x**4,))
        self.assertEqual(self.model.dimension_of(result.invariant), ENERGY)
        self.assertEqual(residual(self.model.force.subs(lam, 0), result.invariant.subs(lam, 0)), 0)
        self.assertEqual(residual(self.model.force, result.invariant), 0)
        self.assertNotEqual(residual(self.model.force, result.invariant + k * x**2), 0)

    def test_search_bound(self):
        self.assertIsNone(discover(replace(self.model, degree=3)).invariant)
        result = discover(replace(self.model, degree=8))
        self.assertEqual((result.degree, result.monomials, result.nullity), (8, 44, 2))
        self.assertEqual(result.invariants, (result.invariant, result.invariant**2))
        self.assertEqual(self.model.dimension_of(result.invariants[1]), ENERGY**2)

    def test_free_motion(self):
        model = read_model(EXAMPLES / "free.toml")
        self.assertEqual(discover(model).invariants, (v,))
        self.assertEqual(model.dimension_of(v), VELOCITY)
        self.assertEqual(discover(replace(model, degree=4)).invariants, (v, v**2, v**3, v**4))

    def test_linear_drag_has_no_kinetic_term(self):
        model = read_model(EXAMPLES / "drag.toml")
        gamma = sp.Symbol("gamma")
        J = m * v + gamma * x
        self.assertEqual(discover(replace(model, degree=1)).invariants, (J,))
        self.assertEqual(discover(model).invariants, (J, J**2, J**3))
        self.assertEqual(model.dimension_of(J), MASS * VELOCITY)
        self.assertNotEqual(residual(model.force, m * v**2 / 2), 0)

    def test_nonlinear_velocity_force(self):
        force, params = parse_force("-b*x*v")
        model = Model(force, params, 2, {})
        self.assertEqual(discover(model).invariants, (2 * m * v + sp.Symbol("b") * x**2,))

    def test_cli_displays_entire_basis_and_emits_all_claims(self):
        buf = io.StringIO()
        with TemporaryDirectory() as tmp, redirect_stdout(buf):
            path = Path(tmp) / "Drag.lean"
            self.assertEqual(main([str(EXAMPLES / "drag.toml"), "--emit", str(path)]), 0)
            self.assertEqual(path.read_text(), (EXAMPLES / "Drag.lean").read_text())
            self.assertIn("(integral3 m p_gamma x v).value t", path.read_text())
        self.assertIn("I1 = gamma*x + m*v", buf.getvalue())
        self.assertIn("I2 = I1^2", buf.getvalue())
        self.assertIn("I3 = I1^3", buf.getvalue())
        self.assertNotIn("энерги", buf.getvalue())

    def test_force_family(self):
        for n in range(1, 7):
            with self.subTest(power=n):
                force, params = parse_force(f"+push - c*x^{n}")
                model = Model(force, params, n + 1, {})
                c, push = sp.symbols("c push")
                expected = m * v**2 / 2 + c * x ** (n + 1) / (n + 1) - push * x
                actual = discover(model).invariant
                self.assertEqual(sp.cancel(actual / expected), sp.ilcm(2, n + 1))
                self.assertTrue(actual.is_polynomial())

    def test_damping(self):
        damped = read_model(EXAMPLES / "damped.toml")
        self.assertEqual(damped.parameters[sp.Symbol("gamma")], Dimension(1, 0, -1))
        self.assertIsNone(discover(damped).invariant)
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(main([str(EXAMPLES / "damped.toml")]), 2)
        self.assertNotIn("VERIFIED", buf.getvalue())

    def test_numeric_parameters_do_not_specialize_theorem(self):
        altered = replace(self.model, values={"m": 2, "k": 0, "lam": 0})
        self.assertEqual(discover(altered), discover(self.model))

    def test_dimensions_are_checked(self):
        with self.assertRaisesRegex(ValueError, "несовместимые"):
            parse_force("-c*v - c*x")
        with self.assertRaisesRegex(ValueError, "Размерности слагаемых"):
            self.model.check(k * x + m * v**2, ENERGY)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "wrong.toml"
            path.write_text('force="-k*x - lam*x^3"\n[dimensions]\nlam=[1,0,-2]')
            with self.assertRaisesRegex(ValueError, "lam"):
                read_model(path)

    def test_reject_code_and_invalid_inputs(self):
        for source in (
            "",
            "-m*x",
            "-x",
            "-k*x^0",
            "-a*v^8",
            "-k*x + k*x",
            "-c*x^7*v",
            "-k*x -- k*x",
            "__import__('os')",
            "k*x; sorry",
            "a*(x+v)",
        ):
            with self.subTest(source=source), self.assertRaises(ValueError):
                parse_force(source)

    def test_checked_in_proof_is_reproducible(self):
        proof = generate(self.model, discover(self.model).invariant)
        self.assertEqual((EXAMPLES / "Duffing.lean").read_text(), proof)
        self.assertIn("Signal I forceDim", proof)
        self.assertIn("Signal I (M𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹)", proof)
        self.assertNotIn("sorry", proof)

    def test_axiom_audit_fails_closed(self):
        prefix = "'Generated.conservation' depends on axioms: "
        self.assertEqual(audit(prefix + "[propext, Classical.choice, Quot.sound]"), sorted(AXIOMS))
        for output in (
            "",
            prefix + "[sorryAx]",
            prefix + "[propext, oracle]",
            "'Other' depends on axioms: [propext]",
            (prefix + "[propext] ") * 2,
        ):
            with self.assertRaises(RuntimeError):
                audit(output)

    def test_axiom_free_proof(self):
        empty = "'SumRule.localTerm' does not depend on any axioms"
        other = "'SumRule.localTerm' depends on axioms: [propext]"
        self.assertEqual(audit(empty + "\n", "SumRule.localTerm"), [])
        self.assertEqual(audit(other, "SumRule.localTerm"), ["propext"])
        for msg in (
            empty + "\n" + other,
            empty + "\n" + empty,
            empty + " [oracle]",
            empty + "\nsorry",
            "misleading " + empty,
            empty + "\n" + other[:-1],
        ):
            with self.assertRaises(RuntimeError):
                audit(msg, "SumRule.localTerm")


if __name__ == "__main__":
    unittest.main()
