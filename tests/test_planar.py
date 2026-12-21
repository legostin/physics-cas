"""Physical identities here are test oracles, never inputs to discovery."""

import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from pathlib import Path

import sympy as sp

from physics_cas.__main__ import main
from physics_cas.discover import discover, residual
from physics_cas.lean import generate
from physics_cas.model import (
    ENERGY,
    Dimension,
    Model,
    m,
    parse_force,
    read_model,
    vx,
    vy,
    x,
    y,
)

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
k, lam, delta, px, py = sp.symbols("k lam delta px py")


class PlanarTests(unittest.TestCase):
    def setUp(self):
        self.radial = read_model(EXAMPLES / "central.toml")
        self.broken = read_model(EXAMPLES / "anisotropic.toml")

    def test_one_quadratic_integral(self):
        self.assertEqual(discover(replace(self.radial, degree=1)).nullity, 0)
        found = discover(self.radial)
        self.assertEqual((found.monomials, found.nullity), (14, 1))
        self.assertEqual(found.invariant, x * vy - y * vx)
        self.assertEqual(self.radial.dimension_of(found.invariant), Dimension(0, 2, -1))

    def test_momentum_coordinates(self):
        found = discover(self.radial, momenta=True)
        self.assertEqual(found.momentum_basis, (x * py - y * px,))
        self.assertEqual(found.invariants, (m * (x * vy) - m * (y * vx),))
        self.assertEqual(self.radial.dimension_of(found.invariant), Dimension(1, 2, -1))
        self.assertEqual(residual(self.radial.force, found.invariant), 0)

    def test_torque_when_symmetry_is_broken(self):
        found = discover(self.radial, momenta=True)
        self.assertEqual(discover(self.broken, momenta=True).nullity, 0)
        self.assertEqual(discover(self.broken).nullity, 0)
        torque = residual(self.broken.force, found.invariant) / m
        self.assertEqual(torque, -delta * x * y)
        self.assertEqual(torque.subs({x: 1, y: 1, delta: 1}), -1)
        self.assertEqual(torque.subs(delta, 0), 0)
        self.assertEqual(tuple(f.subs(delta, 0) for f in self.broken.force), self.radial.force)

    def test_quartic_basis_has_energy_and_square(self):
        model = replace(self.radial, degree=4)
        found = discover(model)
        self.assertEqual((found.monomials, found.nullity), (69, 3))
        h, h2, energy = found.invariants
        self.assertEqual(h2, h**2)
        r2 = x**2 + y**2
        self.assertEqual(energy, sp.expand(2 * m * (vx**2 + vy**2) + 2 * k * r2 + lam * r2**2))
        self.assertEqual(model.dimension_of(energy), ENERGY)
        for expr in found.invariants:
            self.assertEqual(residual(model.force, expr), 0)

    def test_quartic_integral_after_symmetry_breaking(self):
        model = replace(self.broken, degree=4)
        found = discover(model)
        self.assertEqual((found.monomials, found.nullity), (69, 2))
        a, b = found.invariants
        angular = discover(self.radial, momenta=True).invariant
        r2 = x**2 + y**2
        correction = delta * (2 * m * vy**2 + (2 * (k + delta) + lam * r2) * y**2)
        self.assertEqual(sp.expand(a + correction - lam * angular**2 / m), 0)
        energy4 = 2 * m * (vx**2 + vy**2) + 2 * k * r2 + 2 * delta * y**2 + lam * r2**2
        self.assertEqual(sp.expand(b - 2 * a - delta * energy4), 0)
        for i, expr in enumerate((a, b), 1):
            self.assertEqual(sp.expand(expr.subs(delta, 0) - i * lam * angular**2 / m), 0)
        self.assertEqual(
            generate(model, found.invariants), (EXAMPLES / "Anisotropic4.lean").read_text()
        )

    def test_zero_and_velocity_components(self):
        force, params = parse_force(["-b*vx", "0"])
        found = discover(Model(force, params, 1, {}))
        self.assertEqual(set(found.invariants), {vy, m * vx + sp.Symbol("b") * x})
        free = Model(*parse_force(["0", "0"]), 1, {})
        self.assertEqual(set(discover(free).invariants), {vx, vy})

    def test_radial_drag(self):
        # F = -b (r · v) r dissipates kinetic energy while remaining radial.
        model = read_model(EXAMPLES / "radial_drag.toml")
        found = discover(model, momenta=True)
        self.assertEqual(found.momentum_basis, (x * py - y * px,))
        kinetic = m * (vx**2 + vy**2) / 2
        rate = residual(model.force, kinetic) / m
        self.assertEqual(sp.factor(rate), -sp.Symbol("b") * (x * vx + y * vy) ** 2)

    def test_only_unused_coefficients_can_vary_in_proof(self):
        model = Model(*parse_force(["-a*vx", "-b*vy - k*y"]), 1, {})
        found = discover(model)
        self.assertEqual(found.invariants, (m * vx + sp.Symbol("a") * x,))
        source = generate(model, found.invariants)
        self.assertIn("theorem conservation (m p_a : ℝ) (p_b p_k : ℝ → ℝ)", source)
        self.assertIn("forceX p_a (p_b u) (p_k u)", source)
        quartic = replace(self.radial, degree=4)
        source = generate(quartic, discover(quartic).invariants)
        self.assertIn("theorem conservation (m p_k p_lam : ℝ)", source)

    def test_shared_parameter_dimensions_and_grammar(self):
        self.assertEqual(self.radial.parameters[lam], Dimension(1, -2, -2))
        for invalid in (
            [],
            ["0"],
            ["0", "0", "0"],
            [0, 0],
            ["-k*x", "-k*vy"],
            ["-x*y", "0"],
            ["-k*v", "0"],
            ["-k*x*y^7", "0"],
            ["-k*vx", "__import__('os')"],
        ):
            with self.subTest(force=invalid), self.assertRaises(ValueError):
                parse_force(invalid)
        collision = Model(*parse_force(["-px*x", "-px*y"]), 2, {})
        with self.assertRaisesRegex(ValueError, "импульса"):
            discover(collision, momenta=True)

    def test_reproducible_theorems(self):
        for use_momenta, file in ((False, "Central.lean"), (True, "CentralMomenta.lean")):
            result = discover(self.radial, momenta=use_momenta)
            source = generate(self.radial, result.invariants)
            self.assertEqual(source, (EXAMPLES / file).read_text())
            self.assertIn("theorem conservation (m : ℝ) (p_k p_lam : ℝ → ℝ)", source)
            for name in ("hx", "hy", "hvx", "hvy"):
                self.assertIn(f"({name} : ∀", source)
            self.assertNotIn("sorry", source)

    def test_cli(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            self.assertEqual(
                main([str(EXAMPLES / "central.toml"), "--degree", "4", "--momenta"]), 0
            )
        for part in ("мономов 69", "I1 = -px*y + py*x", "[I1] = M L^2 T^-1", "I2 = I1^2", "I3 ="):
            self.assertIn(part, buf.getvalue())
        self.assertNotIn("VERIFIED", buf.getvalue())
