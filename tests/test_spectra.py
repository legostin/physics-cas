"""Finite-range spectra, inverse actions and error-aware radius selection."""

import json
import tempfile
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

import sympy as sp

from physics_cas import exchange, spectral_action, yukawa
from physics_cas.lab import encode
from physics_cas.synthesis_lean import Proof
from research.currents_checks import experiment as charges
from research.spectra_checks import CASES, EXAMPLES, controls, experiment, verify_design

REPORTS = EXAMPLES.parents[1] / "reports/spectra"


def run(data):
    return exchange.experiment(data).report["spectra"]


class ActionTests(unittest.TestCase):
    def test_synthesis(self):
        (model,) = run(experiment("portal"))
        self.assertEqual(model["branches"], [0, 1])
        self.assertEqual((model["vector_mass"], model["radial_charge_abs"]), ("1", "3"))
        action = model["action"]
        self.assertEqual(action["charges"], [["k", "y"], ["0", "1/5"]])
        self.assertEqual(action["hessian"], [["a", "b"], ["b", "4"]])
        self.assertEqual(action["status"], "COMPLETE")
        self.assertEqual(len(action["solutions"]), 2)
        for s in action["solutions"]:
            p = s["parameters"]
            self.assertEqual((p["a"], p["k"]), ("43/16", "0"))
            self.assertEqual(abs(Fraction(p["b"])), Fraction(9, 4))
            self.assertEqual(Fraction(p["b"]) * Fraction(p["y"]), Fraction(-3, 5))
            self.assertTrue(s["matched"])
            first, second = s["spectrum"]
            self.assertEqual(first["mass"], "1")
            self.assertEqual(first["residue"], [["0", "0"], ["0", "1/9"]])
            self.assertEqual(second["mass_squared"], "91/16")
            self.assertTrue(second["invisible"])

    def test_neutrino_lift_changes_range(self):
        # Same atom charge. Here the symmetry-breaking charge depends on a singlet.
        data = experiment("portal")
        del data["spectra"]["design"]
        data["currents"]["insertions"]["chi"] = "3*a"
        one, two = run(data)
        self.assertEqual([one["vector_mass"], two["vector_mass"]], ["1", "4"])
        self.assertEqual(one["vector_couplings"], two["vector_couplings"])
        self.assertEqual(len(one["action"]["solutions"]), 2)
        self.assertFalse(two["action"]["solutions"])

    def test_kinetic_metric_degenerate_eigenspace(self):
        K = sp.Matrix([[2, 1], [1, 2]])
        B = sp.Matrix([[1, 3], [2, 4]])
        modes = spectral_action._modes(K, 4 * K, B)
        self.assertEqual(len(modes), 1)
        self.assertEqual(modes[0][2]["multiplicity"], 2)
        self.assertEqual(modes[0][1], B.T * K.inv() * B)

    def test_spectral_sum_rules(self):
        z = sp.Symbol("z")
        for H in [sp.diag(0, 1, 4), sp.Matrix([[2, 1, 0], [1, 3, 1], [0, 1, 4]])]:
            K = sp.Matrix([[1, 0, 0], [0, 2, 1], [0, 1, 3]])
            B = sp.Matrix([[1, 2], [2, 0], [0, 3]])
            modes = spectral_action._modes(K, H, B)
            for k in range(3):
                total = sum((m**k * poly.subs(z, m) for m, poly, _ in modes), sp.zeros(2))
                actual = B.T * (K.inv() * H) ** k * K.inv() * B
                self.assertTrue(
                    all(abs(x.evalf(40)) < sp.Rational(1, 10**30) for x in total - actual)
                )

    def test_witness_off_node(self):
        # The scalar and vector responses agree at z=1 only.
        proof = Proof()
        w = spectral_action._witness(
            proof, sp.eye(1), sp.Matrix([[7]]), sp.Matrix([[2]]), sp.Matrix([1]), sp.S.One, False
        )
        self.assertEqual(w["momentum_squared"], 2)
        self.assertEqual(w["difference"], "1/9")

    def test_fixed_action(self):
        (m,) = run(experiment("split"))
        (sol,) = m["action"]["solutions"]
        self.assertFalse(sol["matched"])
        self.assertEqual([p["mass"] for p in sol["spectrum"]], ["1/2", "3/2"])
        self.assertEqual(sol["self_pairs"]["H"]["excess"]["2"], ["0", "0"])
        self.assertGreater(Fraction(sol["self_pairs"]["D"]["excess"]["4"][0]), 0)

    def test_incompatible_action(self):
        data = experiment("portal")
        spec = data["spectra"]
        spec["solve"].remove("k")
        spec["mass"] = spec["mass"].replace("k*p", "p/100")
        (m,) = run(data)
        self.assertFalse(m["action"]["solutions"])
        self.assertEqual(m["action"]["status"], "COMPLETE")

    def test_reject_unstable_solutions(self):
        data = experiment("portal")
        spec = data["spectra"]
        spec["solve"] = ["y"]
        spec["mass"] = "1 + n*y*(chi^2-1)/2"
        spec["potential"] = "(chi^2-1)^2/8-s^2"
        action = run(data)[0]["action"]
        self.assertFalse(action["solutions"])
        self.assertEqual(len(action["unstable"]), 2)

    def test_incomplete_polynomial_system(self):
        x, y = sp.symbols("x y")
        solutions, unknown = spectral_action.candidates([x**2 - 2, y - x], (x, y))
        self.assertFalse(solutions)
        self.assertEqual(unknown[0]["reason"], "algebraic")
        solutions, unknown = spectral_action.candidates([x * y], (x, y))
        self.assertFalse(solutions)
        self.assertEqual(unknown[0]["reason"], "free")
        self.assertEqual(spectral_action.candidates([x**2 + 1], (x,)), ([], []))

    def test_gauge_and_vacuum_checks(self):
        for key, value in [
            ("coupling", "0"),
            ("vacuum", ["0", "0"]),
            ("fields", ["chi", "chi"]),
            ("potential", "chi-1"),
            ("potential", "(chi^2-1)^2/8+s"),
            ("potential", "-s^2"),
            ("mass", "chi^2*n"),
            ("mass", "1+n^2*s"),
            ("mass", "1+s/(1+chi^2)"),
            ("kinetic", [["1", "0"], ["0", "-1"]]),
            ("kinetic", [["1", "1"], ["1", "2"]]),
        ]:
            data = experiment("split")
            data["spectra"][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                run(data)

    def test_unsupported_charge_branches(self):
        for kind in ("zero", "two", "flavors", "independent"):
            data = experiment("portal")
            extra = charges(kind)
            data["currents"] = extra["currents"]
            data["currents"]["insertions"] = {"chi": "Q"}
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                run(data)


class RadiusTests(unittest.TestCase):
    def test_exponential_bounds(self):
        with localcontext() as ctx:
            ctx.prec = 100
            for x in ["-128", "-9/10", "0", "1/5000000", "1", "87/5", "128"]:
                q = sp.Rational(x)
                lo, hi = yukawa.exponential(q).rational()
                real = (Decimal(int(q.p)) / int(q.q)).exp()
                self.assertLessEqual(Decimal(int(lo.p)) / int(lo.q), real)
                self.assertGreaterEqual(Decimal(int(hi.p)) / int(hi.q), real)
            with self.assertRaises(ValueError):
                yukawa.exponential(sp.Rational(129))

    def test_three_radii_and_gap(self):
        args = tuple(map(sp.Rational, [1, 1, 2, 4]))

        def g(m):
            return yukawa.gap(*args, sp.Rational(m))

        self.assertLess(g(1).lo, 1)
        self.assertGreater(g(1).hi, -1)
        self.assertTrue(g(0).lo > g("1/2").hi > g("3/4").hi > 0)
        self.assertTrue(g(4).lo > g(2).hi > g("3/2").hi > 0)

    def test_bound_and_calibration(self):
        for name, expected in (
            ("portal", ["1", "2", "4"]),
            ("radii", ["1", "3/2", "4"]),
            ("drift", ["1", "3/2", "3"]),
        ):
            d = run(experiment(name))[0]["design"]
            choice = d["trials"][d["choice"]]
            self.assertTrue(d["unique"])
            self.assertEqual(choice["radii"], expected)
            self.assertEqual(len(d["trials"]), 15)
            self.assertGreater(Fraction(d["two_radii"]["third_normalized"][0]), 0)
            self.assertEqual(d["free_offset_control"]["status"], "CONSTRUCTED")
            if name == "portal":
                self.assertLess(Fraction(choice["upper_weight"][1]), Fraction(56, 10**6))
                self.assertLess(Fraction(d["free_offset_control"]["offset"][1]), 0)

    def test_exact_ties(self):
        data = experiment("radii")
        data["spectra"]["design"].update(calibration="0", errors=["0"] * 7)
        d = run(data)[0]["design"]
        self.assertFalse(d["unique"])
        self.assertEqual(len(d["contenders"]), 15)

    def test_unresolved_tiny_gap(self):
        data = experiment("radii")
        data["spectra"]["design"]["window"] = ["1-1/10^12/10^12", "1+1/10^12/10^12"]
        d = run(data)[0]["design"]
        self.assertIsNone(d["choice"])
        self.assertTrue(all(t["status"] == "UNRESOLVED" for t in d["trials"]))

    def test_invalid_probe_request(self):
        for key, item in [
            ("radii", ["1"] * 7),
            ("errors", ["1"]),
            ("errors", ["-1"] * 7),
            ("window", ["0", "1"]),
            ("window", ["2", "1"]),
            ("calibration", "-1"),
        ]:
            data = experiment("radii")
            data["spectra"]["design"][key] = item
            with self.subTest(key=key), self.assertRaises(ValueError):
                run(data)

    def test_reports(self):
        runs = {}
        for name in CASES:
            run = exchange.replay(REPORTS / f"{name}.json")
            self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())
            runs[name] = run.report
        self.assertEqual(controls(runs), json.loads((REPORTS / "controls.json").read_text()))
        altered = runs["portal"]
        altered["spectra"][0]["design"]["trials"][0]["edge_gaps"][0] = ["0", "0"]
        with self.assertRaises(ArithmeticError):
            verify_design(altered)
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "changed.json"
            p.write_text(encode(altered))
            with self.assertRaises(ValueError):
                exchange.replay(p)
