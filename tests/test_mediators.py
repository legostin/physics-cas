"""Exact positive-mixture synthesis, feasibility and robustness controls."""

import json
import tempfile
import unittest
from pathlib import Path
from random import Random
from unittest.mock import patch

import sympy as sp

from physics_cas import exchange, quadratic
from physics_cas.contrast import Limit
from physics_cas.lab import encode
from research.mediators_checks import CASES, EXAMPLES, ROOT, controls, experiment


class QuadraticTests(unittest.TestCase):
    def test_random_squares_and_counterexamples(self):
        rng = Random(18)
        for n in range(1, 6):
            for k in range(12):
                a = sp.Matrix(
                    n, n, [sp.Rational(rng.randint(-3, 3), rng.randint(1, 4)) for _ in range(n * n)]
                )
                m = a.T * a if k % 2 else a + a.T
                terms, bad = quadratic.squares(m)
                if bad is not None:
                    self.assertLess(bad.dot(m * bad), 0)
                    self.assertFalse(k % 2)
                else:
                    self.assertTrue(all(p > 0 for p, v in terms))
                    self.assertEqual(
                        sum((p * sp.Matrix(v) * sp.Matrix(v).T for p, v in terms), sp.zeros(n)), m
                    )
                    self.assertEqual(len(terms), m.rank())

    def test_off_axis_optimum(self):
        m = sp.Matrix([[2, 1], [1, 2]])
        forms = {"force": [m, -m]}
        for budget in (0, 1):
            r = quadratic.solve(forms, [1, 1], steps=budget)
            self.assertEqual(r.trace[0]["gap"], "2")
            if budget:
                self.assertEqual(r.status, "BOUNDED")
                self.assertEqual(r.lower, r.upper)
                self.assertEqual(r.upper, 1)
                self.assertEqual(r.modes[0].axis, (1, -1))
            else:
                self.assertEqual(r.status, "UNRESOLVED")
                self.assertEqual(r.lower, sp.Rational(1, 2))
                self.assertIsNone(r.upper)

    def test_algebraic_endpoint(self):
        m = sp.Matrix([[2, -1], [-1, 3]])
        r = quadratic.solve({"f": [m, -m]}, [1, 1])
        true = 2 / (5 - sp.sqrt(5))
        self.assertTrue(r.lower < true < r.upper)
        self.assertLessEqual((r.upper - r.lower) / r.upper, sp.Rational(1, 1000))

    def test_strength_interval_exact_fit_and_rejection(self):
        forms = {"s": [sp.eye(2), -sp.eye(2)]}
        for interval, status in [
            ((0, 0), "EXCLUDED"),
            ((0, 1), "EXCLUDED"),
            ((2, 4), "COMPATIBLE"),
            ((0, 4), "COMPATIBLE"),
            ((4, 4), "EXCLUDED"),
        ]:
            r = quadratic.solve(forms, [3, -2], window=interval)
            self.assertEqual(r.status, status)
            if status == "COMPATIBLE":
                total = sum(m.strength for m in r.modes)
                self.assertTrue(2 <= total <= 3)
                self.assertTrue(interval[0] <= total <= interval[1])

    def test_budget_not_exclusion(self):
        forms = {"s": [sp.eye(1)]}
        with patch("physics_cas.quadratic.pivot_game", side_effect=Limit("limit")):
            r = quadratic.solve(forms, [1])
        self.assertEqual(r.status, "UNRESOLVED")
        self.assertFalse(r.modes)

    def test_unknown_when_witness_exists_only_off_grid(self):
        a = sp.Matrix([[0, 1], [1, 0]])
        r = quadratic.solve({"s": [a]}, [-1], window=(1, 1), steps=0)
        self.assertEqual(r.status, "UNRESOLVED")
        self.assertFalse(r.modes)
        self.assertEqual(quadratic.solve({"s": [a]}, [-1], window=(1, 1)).status, "COMPATIBLE")

    def test_invalid_forms(self):
        for forms in (
            {},
            {"s": []},
            {"s": [sp.eye(1), sp.eye(1)]},
            {"s": [sp.Matrix([[1, 1], [0, 1]])]},
        ):
            with self.assertRaises(ValueError):
                quadratic.solve(forms, [1])
        with self.assertRaises(ValueError):
            quadratic.solve({"s": [sp.eye(1)]}, [0])


def setup():
    return {
        "channels": ["x"],
        "composition": {"A": {"x": "1"}, "B": {"x": "-1"}, "O": {"x": "0"}},
        "mediators": {"sectors": ["scalar"]},
        "observations": {"r": {"source": "A", "difference": ["A", "O"], "band": ["-1", "1"]}},
    }


def run(data):
    return exchange.experiment(data).report


class MediatorTests(unittest.TestCase):
    def test_sector_signs_and_conjugate_source(self):
        d = setup()
        d["conjugates"] = {"bar": "A"}
        d["mediators"] = {"strength": ["1", "1"]}
        d["observations"]["r"]["source"] = "bar"
        d["observations"]["r"]["band"] = ["1", "1"]
        a = run(d)
        self.assertEqual(a["compiled"]["forms"]["scalar"], a["compiled"]["forms"]["vector"])
        d["observations"]["r"]["difference"] = ["bar", "O"]
        b = run(d)
        self.assertEqual(b["mediators"]["modes"][0]["sector"], "scalar")
        self.assertNotEqual(b["compiled"]["forms"]["scalar"], b["compiled"]["forms"]["vector"])

    def test_signed_sources(self):
        d = setup()
        d["observations"]["r"]["source"] = {"A": "1", "B": "-1"}
        self.assertEqual(run(d)["mediators"]["upper"], "1/2")

    def test_ratio_and_eta_keep_denominator(self):
        d = setup()
        d["observations"] = {"r": {"source": "A", "ratio": ["O", "A"], "band": ["1/4", "2"]}}
        self.assertEqual(run(d)["mediators"]["upper"], "3")
        d["observations"] = {"r": {"source": "A", "eta": ["A", "O"], "band": ["-1", "1"]}}
        self.assertEqual(run(d)["mediators"]["upper"], "2")

    def test_zero_denominator_is_only_a_limit(self):
        d = setup()
        d["mediators"] = {"sectors": ["vector"]}
        d["composition"]["copy"] = {"x": "1"}
        d["observations"] = {"r": {"source": "A", "ratio": ["copy", "A"], "band": ["1/2", "2"]}}
        r = run(d)["mediators"]
        self.assertTrue(r["closure_only"])
        self.assertEqual(r["upper"], "1")
        d["mediators"]["strength"] = ["1", "1"]
        self.assertEqual(run(d)["mediators"]["status"], "UNRESOLVED")

    def test_hidden_scalar_vector_pair(self):
        r = run(experiment("antimatter"))
        self.assertEqual(r["mediators"]["status"], "UNBOUNDED")
        self.assertEqual([m["axis"] for m in r["mediators"]["modes"]], [["0", "1"]] * 2)
        self.assertEqual(r["mediators"]["predictions"]["alpha_g"], "1")
        earth = r["design"]["attempts"][0]
        self.assertEqual(earth["probes"], ["deuterium_earth"])
        self.assertEqual(earth["modes"][0]["axis"], ["51", "-49"])
        self.assertGreater(len(earth["trace"]), 1)

    def test_synthetic_recovery(self):
        r = run(experiment("recover"))
        sparse = r["sparse"]
        self.assertEqual(sparse["minimum"], 3)
        self.assertTrue(sparse["complete"])
        (i,) = sparse["models"]
        fit = sparse["attempts"][i]
        self.assertEqual(fit["support"], {"scalar": ["x", "y"], "vector": ["y"]})
        self.assertEqual(fit["predictions"], {"xx": "1", "xy": "-1", "yy": "0", "odd": "2"})
        self.assertEqual(len(fit["modes"]), 2)

    def test_empty_support(self):
        d = setup()
        d["mediators"].update(sparse=True, strength=["0", "1"])
        s = run(d)["sparse"]
        self.assertEqual(s["minimum"], 0)
        self.assertEqual(s["attempts"][s["models"][0]]["modes"], [])

    def test_hull_mixture_is_not_witness(self):
        # Both vertices bound the force. Opposite signs fool an independent
        # per-mode relaxation. It cannot certify a common physical model.
        d = setup()
        d["source_ranges"] = {"A": ["A", "B"]}
        d["mediators"]["target"] = "2"
        r = run(d)["mediators"]
        self.assertEqual(r["status"], "UNRESOLVED")
        self.assertNotIn("modes", r)
        self.assertEqual(r["reason"], "no_common_certificate")

    def test_target_and_cost(self):
        d = setup()
        d["mediators"]["target"] = "1/2"
        d["probes"] = {
            "expensive": dict(d["observations"]["r"], scale="8", cost=2),
            "cheap": dict(d["observations"]["r"], scale="2"),
        }
        r = run(d)
        self.assertEqual(r["mediators"]["status"], "ABOVE_TARGET")
        self.assertEqual(r["design"]["winners"], [["cheap"]])
        self.assertTrue(r["design"]["optimal"])

    def test_integer_certificate(self):
        report = run(experiment("robust"))
        (winner,) = [r for r in report["design"]["attempts"] if "upper" in r]
        self.assertEqual(
            winner["dual"]["integer_weights"],
            {"2": "5", "4": "107", "6": "31", "9": "1", "11": "1"},
        )
        self.assertEqual(winner["dual"]["floor"], "1/10")
        self.assertEqual(winner["upper"], "20000366421/1000000000000000")

    def test_unknown_cheaper_plan_prevents_optimality(self):
        d = setup()
        d["source_ranges"] = {"A": ["A", "B"]}
        d["mediators"]["target"] = "2"
        d["probes"] = {"p": dict(d["observations"]["r"], source="B")}
        plan = run(d)["design"]
        self.assertEqual(plan["winners"], [["p"]])
        self.assertFalse(plan["optimal"])

    def test_invalid(self):
        for change in (
            {"mediators": {"sectors": ["ghost"]}},
            {"mediators": {"target": "-1"}},
            {"mediators": {"sparse": True}},
            {"mediators": {"steps": False}},
            {"network": {}},
            {"conjugates": {"A": "B"}},
            {"conjugates": {"C": "Z"}},
            {"source_ranges": {"A": ["A", "B"]}},
            {
                "observations": {
                    "r": {"source": {"A": "2"}, "ratio": ["A", "B"], "band": ["0", "2"]}
                }
            },
            {"observations": {"r": {"source": "A", "eta": ["A", "B"], "band": ["1", "2"]}}},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                run({**setup(), **change})

    def test_replay_integrity(self):
        reports = {}
        for name in CASES:
            source = ROOT / f"reports/mediators/{name}.json"
            case = exchange.replay(source)
            reports[name] = case.report
            self.assertEqual(case.report["input"], experiment(name))
            self.assertEqual(case.certificate(), (EXAMPLES / f"{name}.lean").read_text())
        self.assertEqual(
            controls(reports), json.loads((ROOT / "reports/mediators/controls.json").read_text())
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "corrupt.json"
            reports["robust"]["design"]["cost"] = 0
            path.write_text(encode(reports["robust"]))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(path)
