"""Inversion, minimality, sensitivity and rejection of altered certificates."""

import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

from physics_cas import continuation, exchange, kernel
from research.continuation_checks import CASES, ROOT, controls, experiment

REPORTS = ROOT / "reports/continuation"


def archived(name):
    return json.loads((REPORTS / f"{name}.json").read_text())


class ContinuationTests(unittest.TestCase):
    def test_release(self):
        reports = {}
        for name in CASES:
            run = exchange.replay(REPORTS / f"{name}.json")
            self.assertEqual(run.report["input"], experiment(name))
            self.assertEqual(
                run.certificate(), (ROOT / f"examples/continuation/{name}.lean").read_text()
            )
            reports[name] = run.report
        self.assertEqual(controls(reports), archived("controls"))

    def test_no_solver(self):
        with (
            patch("physics_cas.continuation_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.kernel.maximize", side_effect=AssertionError),
            patch("physics_cas.kernel.fit", side_effect=AssertionError),
        ):
            for name in CASES:
                self.assertEqual(continuation.audit(REPORTS / f"{name}.json"), archived(name))

    def test_continuous(self):
        models = archived("pion")["continuation"]
        self.assertEqual(len(models), 27)
        self.assertEqual(sum(v["fit"]["status"] == "EXCLUDED" for v in models.values()), 25)
        self.assertEqual(sum(v["fit"]["necessary"]["kind"] == "EMPTY" for v in models.values()), 23)
        s = models["S1/3"]["fit"]
        self.assertEqual(set(s["necessary"]["prices"]), {"sum+", "data7-", "sign2.0.0"})
        self.assertLess(Q("1.0178"), Q(s["necessary"]["bound"]))
        self.assertLess(Q(s["sufficient"]["factor"]), Q("1.01781"))
        for name, stop in [("S1/2 T3", "2.88954"), ("S2/3 T2", "2.11635")]:
            model = models[name]
            self.assertEqual(model["fit"]["status"], "WITNESS")
            e = model["extension"]
            self.assertLess(Q(e["through"]), Q(stop))
            self.assertLess(Q(stop), Q(e["fails"]))
            self.assertEqual(Q(e["fails"]) - Q(e["through"]), Q(1, 32768))

    def test_tail_and_target(self):
        s = experiment("recover")["continuation"]
        s["readings"] += [
            ["A", "slope", "0.16666", "0.16667"],
            ["A", "3", "0.74999", "0.75001"],
            ["F", "4", "0.60", "0.60"],
            ["F", "5", "0.595", "0.595"],
        ]
        self.assertEqual(continuation.search(s)["T1"]["fit"]["status"], "WITNESS")
        s["readings"][-1][2:] = ["0.58", "0.58"]
        r = continuation.search(s)["T1"]["fit"]
        self.assertEqual(r["status"], "EXCLUDED")
        self.assertIn("join1", r["necessary"]["prices"])

    def test_kernel(self):
        k = archived("physical")["kernel"]
        self.assertEqual(k["compatible"], [])
        self.assertEqual(k["programs"]["T2"]["rejected_by"], ["SLOPE"])
        p = k["polynomial"]
        self.assertEqual((p["status"], p["degree"]), ("MINIMUM", 4))
        self.assertEqual(p["previous"]["bound"], "23/65")
        self.assertEqual(p["moments"][1], k["ratio"][1])
        for item in k["predictions"].values():
            for d in item.values():
                self.assertLessEqual(abs(Q(d["outer"]) - Q(d["inner"])), Q(1, 1024))
        spec = experiment("physical")["kernel"]
        for key in ("benchmark", "queries", "readings"):
            del spec[key]
        self.assertEqual(
            kernel.synthesize(spec | {"degree": 3})["polynomial"]["status"], "EXCLUDED"
        )
        self.assertEqual(kernel.synthesize(spec | {"small": 0})["polynomial"]["degree"], 1)
        self.assertEqual(
            kernel.synthesize(spec | {"orders": ["3/2", "7/4"]})["polynomial"]["status"],
            "INCOMPATIBLE_ENDPOINTS",
        )

    def test_general_kernel(self):
        k = {
            "threshold_ratio": "1/2",
            "orders": ["1/2", "5/2"],
            "slopes": [["1", "1", "1"], ["1/4", "1/4", "1/4"]],
        }
        p = kernel.synthesize(k)["polynomial"]
        self.assertEqual(p["coefficients"], ["0", "6", "-6"])
        self.assertEqual(p["moments"], ["1", "1/4", "3/40"])
        self.assertEqual(p["previous"]["kind"], "ENDPOINTS")

    def test_reject_evidence(self):
        for name, path in [
            ("pion", ["S1/3", "fit", "necessary", "prices", "data7-"]),
            ("pion", ["S1/2 T3", "extension", "through"]),
            ("pion", ["S2/3 T2", "extension", "exclusion", "necessary", "bound"]),
            ("pion", ["S1/2 T3", "fit", "sufficient", "tail", 0]),
            ("physical", ["polynomial", "previous", "nodes", 1, 1]),
            ("physical", ["polynomial", "coefficients", 1]),
            ("physical", ["comparison", "monopole", "8/5", "gap"]),
            ("physical", ["comparison", "omit_reading", 7, "models", 0, "predictions", 2]),
            (
                "physical",
                ["predictions", "8/5", "low", "exclusion", "proofs", 0, "sections", 0, "power", 0],
            ),
        ]:
            with self.subTest(path=path), tempfile.TemporaryDirectory() as tmp:
                data = archived(name)
                v = data["kernel" if name == "physical" else "continuation"]
                for key in path[:-1]:
                    v = v[key]
                v[path[-1]] = "37"
                f = Path(tmp) / "bad.json"
                f.write_text(json.dumps(data))
                with self.assertRaises(ValueError):
                    continuation.audit(f)

    def test_input(self):
        for changes in [
            {"extent": "0"},
            {"profiles": [["-1"]]},
            {"subdivide": True},
            {"readings": [["A", "4", "0", "1"]]},
            {"readings": [["F", "0", "0", "1", "2"]]},
        ]:
            with self.assertRaises(ValueError):
                continuation.search(experiment("recover")["continuation"] | changes)
        for changes in [
            {"small": -1},
            {"queries": []},
            {"orders": ["2", "3/2"]},
            {"threshold_ratio": "0"},
            {"slopes": [["1", "0", "1"]] * 2},
        ]:
            with self.assertRaises(ValueError):
                kernel.synthesize(experiment("physical")["kernel"] | changes)
