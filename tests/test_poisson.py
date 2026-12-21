"""End-to-end and independent checks of the symmetry calculations."""

import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

from physics_cas.__main__ import main
from physics_cas.discover import discover
from physics_cas.lean import POISSON_THEOREM, audit, generate
from physics_cas.model import Model, m, parse_force, read_model, rho, vx, vy, x, y
from physics_cas.poisson import H, analyze_poisson, bracket, report
from physics_cas.poisson_lean import certificate

ROOT = Path(__file__).resolve().parents[1]
I1, I2, I3, I4 = sp.symbols("I1:5")
g, k, b = sp.symbols("g k b")


def load(name):
    return read_model(ROOT / "examples" / f"{name}.toml")


def analyze(model):
    return analyze_poisson(model, discover(model, momenta=True))


class PoissonTests(unittest.TestCase):
    def test_tangent_derivatives(self):
        model = load("kepler")
        self.assertEqual(bracket(model, x, m * vx), 1)
        self.assertEqual(bracket(model, m * vy, y), -1)
        self.assertEqual(bracket(model, rho, m * vx), -x * rho**3)
        self.assertEqual(bracket(model, rho**2 * (x**2 + y**2), m * vx), 0)

    def test_kepler(self):
        alg = analyze(load("kepler"))
        self.assertEqual(alg.hamiltonian, -I1 / (2 * m))
        self.assertEqual(alg.brackets, {(I2, I3): I4, (I2, I4): -I3, (I3, I4): -2 * m * H * I2})
        self.assertEqual(alg.cyclic["killing_diagonal"], (-2, 4 * H * m, 4 * H * m))
        self.assertEqual(
            alg.cyclic["real_forms"], {"H < 0": "so(3)", "H = 0": "iso(2)", "H > 0": "so(2,1)"}
        )
        self.assertEqual(alg.cyclic["casimir"], I3**2 + I4**2 - 2 * m * H * I2**2)
        self.assertEqual(alg.cyclic["casimir_value"], g**2 * m**2)
        self.assertEqual(analyze(replace(load("kepler"), degree=4)).brackets, alg.brackets)

    def test_rotation_of_generators(self):
        # Reverse the ordering and rescale two generators; no model-name dispatch.
        model = load("kepler")
        found = discover(model)
        energy, angular, ax, ay = found.invariants
        alt = analyze_poisson(model, replace(found, invariants=(3 * ay, -ax, angular, energy)))
        self.assertEqual(alt.cyclic["real_forms"], analyze(model).cyclic["real_forms"])
        self.assertEqual(alt.generators, (I1, I2, I3))

    def test_oscillator_and_resonance(self):
        simple = analyze(load("oscillator_2d"))
        self.assertEqual(simple.cyclic["real_forms"]["k > 0"], "so(3)")
        self.assertEqual(simple.cyclic["basis"], (I1, I2 - H * m, I3))
        other = analyze(load("resonance"))
        self.assertEqual(other.closure, "quadratic")
        self.assertIsNone(other.cyclic)
        self.assertEqual(
            sp.expand(other.brackets[I3, I4] - (2 * m * H - 3 * I1) * (2 * m * H - I1)), 0
        )

    def test_magnetic_and_dissipative(self):
        model = Model(*parse_force(["b*vy", "-b*vx"]), 2, {})
        self.assertEqual(bracket(model, m * vx, m * vy), b)
        alg = analyze(model)
        self.assertEqual(alg.closure, "affine")
        self.assertEqual(alg.brackets[I1, I2], -b)
        self.assertEqual(analyze(load("fields")).closure, "abelian")
        for unsupported in (load("drag"), Model(*parse_force(["b*y", "0"]), 2, {})):
            with self.assertRaises(ValueError):
                bracket(unsupported, x, m * vx)

    def test_free_motion_and_subthreshold(self):
        free = Model(*parse_force(["0", "0"]), 2, {})
        self.assertEqual(analyze(free).cyclic["real_forms"], {"all": "iso(2)"})
        self.assertIsNone(analyze(load("central")).hamiltonian)
        self.assertEqual(analyze(replace(load("central"), degree=4)).generators, (I1,))

    def test_published_proof_and_report_replay(self):
        for path in (ROOT / "reports").glob("*-poisson.json"):
            record = json.loads(path.read_text())
            model = read_model(ROOT / record["model"])
            result = discover(model, momenta=True)
            alg = analyze_poisson(model, result)
            case = record["cases"][0]
            source = generate(model, result.invariants) + certificate(model, result, alg)
            self.assertEqual(source, (ROOT / case["proof_file"]).read_text())
            self.assertEqual(case["poisson"], {**report(alg), "identities_status": "VERIFIED"})
            self.assertIn("#print axioms Generated.poissonRelations", source)

    def test_audit_rejects_untrusted_second_theorem(self):
        message = "'Generated.conservation' depends on axioms: [propext]\n"
        with self.assertRaises(RuntimeError):
            audit(message, POISSON_THEOREM)
        with self.assertRaises(RuntimeError):
            audit(
                message + "'Generated.poissonRelations' depends on axioms: [oracle]",
                POISSON_THEOREM,
            )

    def test_poisson_family_cli(self):
        with (
            TemporaryDirectory() as tmp,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            target = Path(tmp) / "table.json"
            self.assertEqual(
                main(
                    [
                        str(ROOT / "examples/orbit_family.toml"),
                        "--vary",
                        "b",
                        "--poisson",
                        "--json",
                        str(target),
                    ]
                ),
                0,
            )
            doc = json.loads(target.read_text())
            self.assertTrue(doc["momenta"])
            self.assertEqual([c["poisson"]["closure"] for c in doc["cases"]], ["abelian", "linear"])
            self.assertEqual(doc["cases"][1]["poisson"]["identities_status"], "SYMBOLIC")
            self.assertEqual(main([str(ROOT / "examples/drag.toml"), "--poisson"]), 1)
