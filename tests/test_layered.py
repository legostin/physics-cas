"""Finite sources, free offsets, response integrals and proof export."""

import json
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

from physics_cas import exchange
from physics_cas.lab import encode
from physics_cas.layered import decay
from research.layered_checks import CASES, EXAMPLES, controls, experiment

REPORTS = EXAMPLES.parents[1] / "reports/layered"


def result(data):
    return exchange.experiment(data).report["layered"]


class LayerTests(unittest.TestCase):
    def test_published_inputs(self):
        out = result(experiment("decca"))
        self.assertEqual(out["status"], "BOUNDED")
        self.assertEqual(len(out["trials"]), 105)
        self.assertTrue(out["unique"])
        best = out["trials"][out["choice"]]
        self.assertEqual(best["nm"], ["162", "400", "550", "746"])
        lo, hi = map(F, best["upper_drop_mPa"])
        self.assertLess(F("111.05507989"), lo)
        self.assertLess(hi, F("111.05508"))
        self.assertEqual(F(out["claim"]["upper_drop_mPa"]), F("111.05508"))
        self.assertEqual(
            [p["range_nm"] for p in out["probes"] if "upper_alpha" in p],
            ["30", "50", "75", "300", "500"],
        )

    def test_common_offset(self):
        data = experiment("irregular")
        before = result(data)
        for row in data["layered"]["readings"]:
            row[1] = "-32000000"
        after = result(data)
        self.assertEqual(before["trials"], after["trials"])
        self.assertEqual(before["choice"], after["choice"])
        self.assertEqual(after["claim"]["kind"], "NUMERIC")

    def test_vanishing_errors_and_ties(self):
        data = experiment("irregular")
        for row in data["layered"]["readings"]:
            row[2] = "0"
        out = result(data)
        self.assertFalse(out["unique"])
        self.assertEqual(out["contenders"], [0, 1, 2])
        self.assertEqual(out["trials"][0]["upper_drop_mPa"], ["0", "0"])

    def test_inconsistent_has_priority(self):
        data = experiment("contradiction")
        data["layered"]["readings"].insert(2, ["65", "0", "0"])
        out = result(data)
        self.assertTrue(any(t["status"] == "BOUNDED" for t in out["trials"]))
        self.assertEqual(out["status"], "INCONSISTENT")
        self.assertIsNone(out["choice"])
        self.assertEqual(out["claim"]["kind"], "CONTRADICTION")

    def test_signed_data(self):
        out = result(experiment("contradiction"))
        self.assertEqual(out["trials"][0]["budget"], ["-1", "-1"])
        self.assertEqual(out["contradictions"], [0])
        self.assertIn("False", exchange.experiment(experiment("contradiction")).certificate())

    def test_no_numeric_promise_on_unresolved(self):
        data = experiment("irregular")
        data["layered"].update(vector_nm="1/100", window_nm=["1/200", "1/50"])
        run = exchange.experiment(data)
        self.assertEqual(run.report["layered"]["status"], "UNRESOLVED")
        with self.assertRaises(ValueError):
            run.certificate()

    def test_symbolic_fallback(self):
        data = experiment("irregular")
        data["layered"]["window_nm"][0] = "1"
        run = exchange.experiment(data)
        self.assertEqual(run.report["layered"]["claim"]["kind"], "EXACT_EXPRESSION")
        self.assertIn("/ min (Layered.gap", run.certificate())

    def test_exponential_tail(self):
        near = decay(sp.Integer(128))
        far = decay(sp.Integer(2000))
        self.assertEqual(far.lo, 0)
        self.assertEqual(near.hi, far.hi)
        self.assertGreater(far.hi, 0)
        with self.assertRaises(ValueError):
            decay(-1)

    def test_same_density_interfaces(self):
        data = experiment("decca")
        spec = data["layered"]
        spec["readings"] = spec["readings"][:4]
        app = spec["apparatus"]
        app.update(sphere=[["151300", "1200"]], plate=[["600", "1420"]])
        old = result(data)["probes"]
        app.update(
            sphere=[["9", "1200"], ["151291", "1200"]], plate=[["42", "1420"], ["558", "1420"]]
        )
        self.assertEqual(old, result(data)["probes"])

    def test_reject_bad_layers(self):
        for change in [
            {"radius_nm": "150000"},
            {"plate": [["0", "2330"]]},
            {"sphere": [["151300", "-1"]]},
            {"plate": []},
            {"sphere": "gold"},
            {"probe_nm": ["50", "50"]},
            {"probe_nm": ["0"]},
            {"units": "cm"},
        ]:
            data = experiment("decca")
            data["layered"]["readings"] = data["layered"]["readings"][:4]
            data["layered"]["apparatus"].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                result(data)

    def test_reject_bad_input(self):
        for change in [
            {"vector_nm": "50"},
            {"window_nm": ["70", "0"]},
            {"missing": True},
            {"readings": [["1", "0", "1"]] * 4},
            {"readings": [["1", "0"]] * 4},
            {"readings": [["1", "0", "0"]] * 3},
            {"readings": [[str(i), "0", "-1"] for i in range(1, 5)]},
            {"window_nm": [10.1, "300"]},
        ]:
            data = experiment("irregular")
            data["layered"].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                result(data)
        with self.assertRaises(ValueError):
            result({**experiment("irregular"), "spectra": {}})

    def test_probe_too_weak(self):
        data = experiment("decca")
        data["layered"]["apparatus"]["probe_nm"] = ["1/1000"]
        (probe,) = result(data)["probes"]
        self.assertFalse(probe["resolved"])
        self.assertNotIn("upper_alpha", probe)

    def test_replay_detects_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "fake.json"
            saved = exchange.experiment(experiment("irregular")).report
            saved["layered"]["claim"]["upper_drop_mPa"] = "0"
            path.write_text(json.dumps(saved))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(path)

    def test_reproduce_including_independent_controls(self):
        runs = {}
        for name in CASES:
            run = exchange.replay(REPORTS / f"{name}.json")
            self.assertEqual(run.report["input"], experiment(name))
            self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())
            runs[name] = run.report
        self.assertEqual(encode(controls(runs)), (REPORTS / "controls.json").read_text())
