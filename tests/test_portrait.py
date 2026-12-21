import unittest
from dataclasses import replace
from pathlib import Path

from physics_cas.discover import discover
from physics_cas.lean import generate
from physics_cas.model import m, read_model, v
from physics_cas.portrait import portrait


class PortraitTests(unittest.TestCase):
    def setUp(self):
        self.model = read_model(Path(__file__).resolve().parents[1] / "examples/duffing.toml")
        self.integral = discover(self.model).invariant
        self.source = generate(self.model, self.integral)

    def test_unverified_portrait(self):
        page = portrait(self.model, self.integral, self.source, None)
        self.assertIn("Lean не запускался", page)
        self.assertNotIn("проверено в Lean", page)
        self.assertNotIn("@@", page)
        self.assertIn("0 &lt; m", page)
        self.assertIn("I₁ = 4 · E", page)

    def test_no_unrelated_integral(self):
        with self.assertRaises(ValueError):
            portrait(self.model, self.integral + m * v**2, self.source, None)
        for factor in (0, m):
            with self.assertRaises(ValueError):
                portrait(self.model, factor * self.integral, self.source, None)

    def test_rescaled_integral(self):
        expr = self.integral * 2
        page = portrait(self.model, expr, generate(self.model, expr), None)
        self.assertIn("I₁ = 8 · E", page)

    def test_no_silent_clamping(self):
        for mass in (20, 0.15):
            with self.subTest(mass=mass), self.assertRaises(ValueError):
                portrait(
                    replace(self.model, values=self.model.values | {"m": mass}),
                    self.integral,
                    self.source,
                    None,
                )
