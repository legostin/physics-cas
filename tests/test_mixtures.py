"""Primal and dual tests for continuous exponential spectra."""

import json
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import cone, envelope, exchange, mixtures
from physics_cas.contrast import Limit
from physics_cas.lab import encode
from physics_cas.validated import Unresolved
from research.mixtures_checks import CASES, EXAMPLES, FORMAL, controls, experiment

REPORTS = EXAMPLES.parents[1] / "reports/mixtures"


class ConeTests(unittest.TestCase):
    def test_signed_constraints(self):
        # 1 ≤ x+y ≤ 3, x ≤ 2, 2y ≤ 3.
        sol = cone.maximize([[-1, 1, 1, 0], [-1, 1, 0, 2]], [-1, 3, 2, 3], [1, 2])
        self.assertEqual(sol.x, (F(3, 2), F(3, 2)))
        self.assertEqual(sol.value, F(9, 2))
        self.assertEqual(sol.prices, (0, 1, 0, F(1, 2)))

    def test_negative_maximum(self):
        sol = cone.maximize([[-1, 1]], [-3, 5], [-2])
        self.assertTrue(sol.feasible)
        self.assertEqual(sol.value, -6)

    def test_empty_farkas(self):
        sol = cone.maximize([[-1, 1]], [-2, 1], [1])
        self.assertFalse(sol.feasible)
        self.assertLess(sol.value, 0)
        self.assertEqual(sol.prices[0], sol.prices[1])

    def test_limits(self):
        with self.assertRaises(Limit):
            cone.maximize([[-1]], [0], [1])
        with self.assertRaises(Limit):
            cone.maximize([[1]], [1], [1], pivots=0)
        with self.assertRaises(ValueError):
            cone.maximize([[1, 2]], [2], [1])


class MixtureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runs = {k: exchange.experiment(experiment(k)) for k in CASES}
        cls.out = {k: v.report["mixtures"] for k, v in cls.runs.items()}

    def test_unrestricted(self):
        out = self.out["decca"]
        case = out["cases"][-1]
        self.assertEqual(case["status"], "BRACKETED")
        self.assertGreater(F(case["witness"]["drop"][0]), F("95.68426"))
        self.assertLess(F(case["upper"]), F("95.68427"))
        self.assertGreater(F(case["witness"]["vector"]), 10**15)
        self.assertEqual(len(case["certificate"]["pivots"]), 3)
        self.assertEqual(out["threshold"]["claim"]["kind"], "EXTREMES")

    def test_bounded_support_changes_target(self):
        a, b = self.out["decca"], self.out["finite"]
        self.assertEqual(a["cases"][2]["target"], "ATTAINABLE")
        self.assertEqual(b["cases"][2]["target"], "EXCLUDED")
        self.assertEqual(b["cases"][3]["target"], "EXCLUDED")
        self.assertEqual(b["cases"][4]["target"], "ATTAINABLE")
        th = b["threshold"]
        self.assertLess(F("11.87441571"), F(th["lower"]))
        self.assertLess(F(th["upper"]), F("11.87441573"))
        self.assertEqual(th["claim"]["kind"], "THREE_READINGS")
        face = th["attained"]
        self.assertEqual(face["active"], [2, 8, 16])
        lo, hi = map(F, face["minimum"])
        self.assertTrue(F(th["lower"]) < lo <= hi < F(th["upper"]))
        self.assertLess(hi - lo, F(1, 10**28))
        self.assertGreater(F(face["inactive_slack"]), F("0.014"))
        self.assertEqual(F(th["construction"]["upper"]), F("11.87442"))
        self.assertEqual([z["rate"] for z in th["witness"]["modes"]], ["1/500", "1/30"])
        self.assertGreaterEqual(F(th["witness"]["drop"][0]), 40)

    def test_adding_a_column_after_empty_master(self):
        cases = self.out["relaxation"]["cases"]
        self.assertEqual([c["status"] for c in cases], ["REJECTED"] * 2 + ["BRACKETED"] * 2)
        case = cases[2]
        self.assertEqual(case["trace"][0]["master"], "EMPTY")
        self.assertIn("add_rate", case["trace"][0])
        self.assertEqual(case["trace"][-1]["master"], "FEASIBLE")
        self.assertEqual(len(case["witness"]["profile_weights"]), 1)
        self.assertEqual(self.out["relaxation"]["comparisons"][0]["points"], ["2", "10"])
        with self.assertRaises(ValueError):
            self.runs["relaxation"].certificate()

    def test_witness_survives_budget_exhaustion(self):
        data = experiment("finite")
        data["mixtures"].update(caps=["100"], steps=1)
        case = exchange.experiment(data).report["mixtures"]["cases"][0]
        self.assertEqual(case["status"], "WITNESS")
        self.assertNotIn("upper", case)
        self.assertIn("reason", case)
        with patch.object(envelope, "certify", side_effect=Unresolved("test")):
            case = exchange.experiment(data).report["mixtures"]["cases"][0]
        self.assertEqual(case["status"], "WITNESS")

    def test_empty_master_is_not_rejection(self):
        data = experiment("relaxation")
        data["mixtures"].update(caps=["1"], steps=1)
        case = exchange.experiment(data).report["mixtures"]["cases"][0]
        self.assertEqual(case["status"], "UNRESOLVED")
        self.assertEqual(case["target"], "UNRESOLVED")
        self.assertIn("add_rate", case["trace"][0])

    def test_unknown_constant_drift_cancels(self):
        data = experiment("finite")
        s = data["mixtures"]
        s.update(caps=["10"], profiles=[["10000"] * len(s["samples"])])
        for row in s["samples"]:
            row[1] = str(F(row[1]) + 9000)
        case = exchange.experiment(data).report["mixtures"]["cases"][0]
        self.assertAlmostEqual(float(F(case["upper"])), 37.96966257, places=7)
        self.assertEqual(case["target"], "EXCLUDED")

    def test_no_false_rejection_at_zero(self):
        data = experiment("finite")
        s = data["mixtures"]
        s.update(samples=[[str(i), "0", "0"] for i in range(4)], caps=["0"], target="0", probes=[])
        out = exchange.experiment(data).report["mixtures"]
        case = out["cases"][0]
        self.assertEqual(case["status"], "BRACKETED")
        self.assertEqual(case["upper"], "0")
        self.assertEqual(case["target"], "ATTAINABLE")
        self.assertNotIn("threshold", out)

    def test_boundary_and_sign_guards(self):
        p, _ = mixtures.parse(experiment("finite")["mixtures"])
        for rate, weight, amp in [(1, 1, 0), (p.high, -1, 0), (p.high, 1, 1)]:
            model = mixtures.Model(((rate, weight),), amp, 0, ())
            with self.assertRaises(Unresolved):
                model.validate(p, 0)

    def test_bad_queries(self):
        for change in (
            {"caps": [-1]},
            {"caps": ["-1"]},
            {"caps": ["0", "0/2"]},
            {"rate": "0"},
            {"support": ["1/10", "1/2"]},
            {"window": ["1/50", "1/75"]},
            {"profiles": [["1", "2"]]},
            {"probes": [["1", "0"]]},
            {"steps": 0},
            {"steps": True},
            {"steps": 1000},
            {"probes": [["162", "0"], ["162", "1"]]},
            {"extra": "1"},
        ):
            data = experiment("finite")
            data["mixtures"].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                exchange.experiment(data)

    def test_tampering_with_boxes_and_cover(self):
        report = deepcopy(self.runs["finite"].report)
        report["mixtures"]["cases"][0]["certificate"]["cover"].pop()
        with self.assertRaises(ArithmeticError):
            controls({"finite": report})
        data = deepcopy(self.runs["relaxation"].report)
        data["mixtures"]["cases"][2]["witness"]["modes"][0]["weight"] = "10"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "example.json"
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(path)

    def test_inequality_between_mesh_points(self):
        # A narrow negative dip near m=ln(2). Endpoints alone miss it.
        q = sp.Rational
        times = (sp.S.Zero, sp.S.One, sp.Integer(2))
        coeff = [mixtures.point(v) for v in (q(2499, 10000), -1, 1)]
        # q(0) is not zero for these three coefficients. Check the dip
        # only on a compact subinterval away from the anchor.
        _, bad = envelope._cover(
            times, coeff, q(7, 10), q(3, 5), q(4, 5), False, False, 4096, (q(1, 2), q(1))
        )
        self.assertTrue(q(67, 100) < bad < q(72, 100))

    def test_replay_checks(self):
        for k, run in self.runs.items():
            self.assertEqual(encode(run.report), (REPORTS / f"{k}.json").read_text())
            if k in FORMAL:
                self.assertEqual(run.certificate(), (EXAMPLES / f"{k}.lean").read_text())
        actual = controls({k: v.report for k, v in self.runs.items()})
        self.assertEqual(encode(actual), (REPORTS / "controls.json").read_text())
