"""Chart domains, nonlinear elimination, real slices and self-consistent solutions."""

import io
import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import sympy as sp

from physics_cas import curved, locus, slices
from physics_cas.curvature import phi
from physics_cas.lab import encode
from research import curved_checks

ROOT = Path(__file__).resolve().parents[1]
MODELS = ROOT / "examples/curved"
REPORTS = ROOT / "reports/curved"
a, b, x = sp.symbols("a b x")


def load(name):
    return tomllib.loads((MODELS / f"{name}.toml").read_text())


def flat(**options):
    return {
        "coordinates": ["t", "x"],
        "parameters": ["a", "b"],
        "metric": [["-1", "0"], ["0", "1"]],
    } | options


def solve(*exprs, unknowns=(a, b), guards=()):
    rows = locus.obligations(dict(enumerate(exprs)), (x,))
    return locus.solve(rows, (x,), unknowns, (a, b), guards)


class LocusTests(unittest.TestCase):
    def test_pivot_chain(self):
        result = solve(a - b**2, b - 3)
        self.assertEqual(result.substitutions, {a: 9, b: 3})
        self.assertFalse(result.relations)

    def test_inconsistent_after_last_pivot(self):
        self.assertTrue(solve(a - 1, b - 2, a + b).inconsistent)

    def test_keep_both_signs_and_no_real_claim(self):
        result = solve(a**2 - b, unknowns=(a,))
        self.assertEqual(result.relations, (a**2 - b,))
        self.assertFalse(result.substitutions)
        self.assertFalse(solve(a**2 + 1).inconsistent)

    def test_no_generic_division(self):
        self.assertEqual(solve(a * b, unknowns=(a,)).relations, (a * b,))
        self.assertEqual(solve(a * b, unknowns=(a,), guards=(b,)).substitutions, {a: 0})
        self.assertTrue(solve(a * b, guards=(a, b)).inconsistent)
        self.assertEqual(solve(a - b, b**2 - 1, guards=(a + b,)).relations, (b**2 - 1,))

    def test_nonempty_chart_condition(self):
        self.assertTrue(solve(a, b, guards=(a * x + b,)).inconsistent)
        self.assertFalse(solve(a, guards=(a * x + b,)).inconsistent)
        self.assertFalse(solve(a, guards=(x - a,)).inconsistent)

    def test_rational_coefficients(self):
        result = solve((a * b - 1) / (a * x - 1), unknowns=(a,))
        self.assertEqual(result.relations, (a * b - 1,))
        mult, rem = result.divide((a * b - 1) * (x**2 + 1), (x,))
        self.assertEqual((mult, rem), ((x**2 + 1,), 0))

    def test_slice_multiplicity_poles_and_endpoints(self):
        events, segments = slices.isolate(x, {"a": x**2 * (x - 1) / (x - 2), "b": 1 / x}, 0, 2)
        self.assertEqual(len(events), 3)
        self.assertEqual(
            events[0]["hits"],
            [{"name": "a", "kind": "zero", "order": 2}, {"name": "b", "kind": "pole", "order": 1}],
        )
        self.assertEqual([s["signs"]["a"] for s in segments], [1, -1])

    def test_isolation_not_numerical_sampling(self):
        events, segments = slices.isolate(x, {"A": (x - 1) * (x - 1 - sp.Rational(1, 10**9))}, 0, 2)
        self.assertEqual(len(events), 2)
        self.assertEqual([s["signs"]["A"] for s in segments], [1, -1, 1])


class ChartTests(unittest.TestCase):
    def test_flat_and_nonzero_vacuum_energy(self):
        run = curved.experiment(flat(theory={"energy": "a"}, solve=["a"]))
        self.assertEqual(run.solution.substitutions, {a: 0})
        self.assertEqual(run.system.ricci_scalar, 0)
        self.assertEqual(
            curved.experiment(flat(theory={"energy": "1"})).report["status"], "FAILED_IDENTITIES"
        )

    def test_scalar_equation_still_required_for_constant_field(self):
        run = curved.experiment(flat(theory={"energy": "phi"}))
        self.assertEqual(run.report["residuals"], {"scalar": "-1"})
        with self.assertRaises(ValueError):
            run.certificate()

    def test_off_shell_identities_with_coordinate_mixing(self):
        data = flat(
            metric=[["-x^2", "1"], ["1", "0"]],
            vector=["x*t", "t^2"],
            scalar="t+x",
            theory={
                "energy": "phi^3",
                "kinetic": "1-phi",
                "curvature": "1+a*phi",
                "gauge": "1+phi^2",
            },
        )
        obj = curved.model(data).system
        self.assertEqual(obj.identities, (0, 0, 0))
        self.assertTrue(any(obj.maxwell))
        self.assertNotEqual(obj.scalar_equation, 0)
        self.assertEqual(obj.ricci_scalar, -2)

    def test_gauge_invariance(self):
        data = flat(vector=["t*x", "t^2"])
        first = curved.model(data).system
        other = curved.model(data | {"vector": ["t*x+2*t*x", "t^2+t^2"]}).system
        self.assertEqual(first.strength, other.strength)
        self.assertEqual(first.maxwell, other.maxwell)
        self.assertEqual(first.metric_equation, other.metric_equation)

    def test_no_singular_solution_from_cancellation(self):
        run = curved.experiment(flat(solve=["a"], theory={"energy": "a^2/a"}))
        self.assertEqual(run.report["status"], "INCONSISTENT")
        with self.assertRaises(ValueError):
            run.certificate()

    def test_invalid_specs(self):
        for options in (
            {"metric": [["0", "0"], ["0", "0"]]},
            {"coordinates": ["phi", "x"]},
            {"metric": [["1", "a"], ["b", "1"]]},
            {"theory": {"energy": "x"}},
            {"theory": {"gauge": "1/phi"}},
            {"theory": {"force": "0"}},
            {"vector": ["t"]},
            {"solve": ["a"], "fixed": {"a": "0"}},
            {"nonzero": ["a"], "fixed": {"a": "0"}},
            {"unknown": ["x"]},
            {"parameters": ["a", "a"]},
            {"scalar": "__import__('os')"},
        ):
            with self.subTest(options=options), self.assertRaises((TypeError, ValueError)):
                curved.experiment(flat(**options))

    def test_conditions_restrict_slices(self):
        values = {
            "axis": "x",
            "direction": "t",
            "interval": ["0", "2"],
            "at": {"t": "0", "a": "2", "b": "4"},
        }
        data = flat(theory={"energy": "a^2-b"}, solve=["a"], slice=[values])
        run = curved.experiment(data)
        self.assertEqual(run.report["status"], "CONDITIONAL")
        self.assertEqual(run.report["slices"][0]["events"], [])
        for at in ({"t": "0", "a": "2", "b": "5"}, {"t": "0", "b": "4"}):
            with self.assertRaises(ValueError):
                curved.experiment(data | {"slice": [values | {"at": at}]})

    def test_cli_integrity_and_overrides(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stderr(io.StringIO()),
            redirect_stdout(io.StringIO()),
        ):
            src = str(MODELS / "dyon.toml")
            path = Path(tmp) / "chart.json"
            self.assertEqual(curved.main([src, "--set", "P=2", "--json", str(path)]), 0)
            self.assertEqual(curved.main(["--replay", str(path)]), 0)
            data = json.loads(path.read_text())
            self.assertEqual(data["input"]["fixed"], {"P": "2"})
            data["fit"]["parameters"]["b"] = "0"
            path.write_text(encode(data))
            self.assertEqual(curved.main(["--replay", str(path)]), 1)
            self.assertEqual(curved.main([src, "--set", "Q=1", "--set", "Q=0"]), 1)
            self.assertEqual(curved.main([src, "--set", "x=1"]), 1)


class CurvedBenchmarks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.hair = curved.replay(REPORTS / "hair.json")

    def test_regeneration(self):
        for name in ("dyon", "melvin", "hair"):
            run = self.hair if name == "hair" else curved.replay(REPORTS / f"{name}.json")
            self.assertEqual(run.report["input"], load(name))
            self.assertEqual(run.report["checked_components"], 21)
            self.assertEqual(run.report["initial"]["differential_identities"], ["0"] * 5)
            self.assertEqual(run.certificate(), (MODELS / f"{name}.lean").read_text())
            for part in run.parts:
                predicted = sum(
                    m * p for m, p in zip(part.multipliers, run.solution.relations, strict=True)
                )
                self.assertEqual(sp.expand(sum(part.numerators) - predicted), 0)

    def test_conformal_branch(self):
        run = self.hair
        self.assertEqual(run.system.curvature, 1 - phi**2 / 6)
        self.assertEqual(run.system.gauge, 1)
        self.assertEqual(run.report["status"], "CONDITIONAL")
        self.assertEqual(len(run.solution.substitutions), 14)
        self.assertEqual(len(run.solution.relations), 2)
        self.assertEqual(run.report["fit"]["parameters"]["s"], "M")
        self.assertEqual(run.report["fit"]["parameters"]["b"], "M**2")
        self.assertEqual(run.report["ricci_scalar"], "4*L")
        self.assertEqual([len(c["events"]) for c in run.report["slices"]], [3, 2])
        self.assertEqual(
            [s["signs"]["curvature"] for s in run.report["slices"][0]["segments"]], [-1, -1, 1, 1]
        )
        self.assertTrue(
            all(s["signs"]["curvature"] == 1 for s in run.report["slices"][1]["segments"])
        )

    def test_higher_pole_specs(self):
        # scripts/curved --replay also reruns both expensive eliminations.
        for n in (2, 3):
            data = json.loads((REPORTS / f"hair_{n}.json").read_text())
            self.assertEqual(data["input"], load("hair") | {"fixed": {"n": str(n)}})
            self.assertEqual(data["fit"]["relations"], ["1"])
            self.assertEqual(data["status"], "INCONSISTENT")

    def test_independent_reductions(self):
        actual = curved_checks.calculate()
        self.assertEqual(sum(actual["checks"].values()), 89)
        self.assertEqual([r["between_horizons"] for r in actual["samples"]], [True, False])
        self.assertEqual(encode(actual), (REPORTS / "controls.json").read_text())
