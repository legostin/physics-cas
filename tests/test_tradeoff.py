import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import lab, tradeoff_check, tradeoff_lean, workflow
from physics_cas import tradeoff as m
from physics_cas.ceiling_cones import value
from physics_cas.tradeoff_problem import directions, parse
from research.tradeoff_census import read
from research.tradeoff_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def independent(r):
    tradeoff_check.verify(r, parse(r["input"]))


class Search(unittest.TestCase):
    def test_contrast(self):
        a = m.study(load("contrast"))
        self.assertEqual(a["winner"]["curve"], [["1", "-2", "1"], ["1", "0", "0"]])
        self.assertEqual(a["winner"]["coefficients"], ["1/2", "1/2"])
        self.assertEqual(a["winner"]["monotonicity"]["status"], "nonincreasing")
        self.assertEqual(m.observe(a, load("low")), saved("low"))

    def test_cancellation(self):
        z = saved("trio")
        self.assertEqual(z["winner"]["weights"], [1] * 3)
        self.assertEqual(z["trace"][-1]["degree"], 3)
        self.assertEqual(z["winner"]["curve"][0], ["1", "-3", "3", "-1"])
        self.assertEqual(saved("ellipse")["trace"][-1]["degree"], 4)

    def test_monotonicity(self):
        for k, tag in (
            ("source", "nondecreasing"),
            ("purity", "nonmonotone"),
            ("low", "constant"),
            ("demo", "nonincreasing"),
        ):
            self.assertEqual(saved(k)["winner"]["monotonicity"]["status"], tag)
        self.assertEqual(saved("weight")["winner"]["coefficients"], ["1/10", "3/10"])

    def test_radius(self):
        z = m.study(load("contrast") | {"order": 1})
        self.assertEqual(z["status"], "excluded")
        self.assertEqual(len(z["trace"]), 2)
        self.assertTrue(all(t["result"]["status"] == "counterexample" for t in z["trace"]))
        self.assertEqual(m.observe(z, {"order": 2})["status"], "optimal")
        self.assertEqual(m.observe(z, {"order": 2, "depth": 0})["status"], "unresolved")

    def test_directions(self):
        self.assertEqual(set(directions(2, 3)), {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)})
        self.assertEqual(list(directions(1, 8)), [(1,)])
        self.assertEqual(len(list(directions(2, 10))), 33)

    def test_nonpositive(self):
        z = saved("null")
        self.assertEqual(z["denominator"]["value"], "0")
        self.assertEqual(z["denominator"]["point"], [1, 1, 0])
        self.assertIsNone(z["winner"])
        for k in (0, -1):
            z = m.study(load("contrast") | {"denominator": [[k, 2, 0, 0]]})
            self.assertEqual(z["status"], "nonpositive")
            self.assertEqual(z["denominator"]["value"], str(k))
            independent(z)

    def test_one_axis(self):
        z = m.study(
            {
                "mode": "form",
                "axes": ["u", "v"],
                "weights": ["1/2", "3/2"],
                "direction": "min",
                "numerator": [["-1/2", 1, 0]],
                "denominator": [[1, 1, 0], [1, 0, 1]],
            }
        )
        self.assertEqual(z["winner"]["curve"], [["-1", "3/2"], ["2", "-2"]])
        self.assertEqual(z["winner"]["monotonicity"]["status"], "nondecreasing")
        independent(z)

    def test_zero(self):
        z = m.study(load("contrast") | {"numerator": [[1, 0, 0, 2], [-1, 0, 0, 2]]})
        self.assertEqual(z["winner"]["curve"][0], ["0", "0", "0"])
        self.assertEqual(z["winner"]["difference"], [])
        independent(z)

    def test_denominator_budget(self):
        self.assertEqual(saved("blank")["status"], "unresolved")
        self.assertEqual(saved("blank")["trace"], [])
        self.assertNotEqual(saved("stopped")["trace"], [])
        actual = m.observe(saved("blank"), {"depth": 3})
        expected = saved("ellipse")
        expected["input"]["depth"] = 3
        self.assertEqual(actual, expected)

    def test_raw_comparisons(self):
        for k in ("demo", "trio", "ellipse", "weight", "low", "source"):
            z = saved(k)
            p = parse(z["input"])
            first = p.pair[0].copy()
            ray = z["winner"]["weights"]
            sec = p.section(ray)
            diff, d = p.compare(sec)
            self.assertEqual(first, p.pair[0])
            for x in product((0, 1, 2), repeat=p.n):
                if not any(x):
                    continue
                y = (sum(w * t for t, w in zip(x[:-1], p.weights[:-1], strict=True)), x[-1])
                a, b = (value(f, x) for f in p.pair)
                c, e = (value(f, y) for f in sec)
                self.assertGreater(min(b, e), 0)
                self.assertEqual(
                    value(diff, x), p.sign * (b * c - a * e) / (b if d == p.degree else 1)
                )
                self.assertLessEqual(p.sign * a / b, p.sign * c / e)

    def test_inputs(self):
        for patch in (
            {"weights": [-1, 1, 2]},
            {"weights": [1, 0, 1]},
            {"weights": [2]},
            {"weights": [1, 2.3, 3]},
            {"axes": ["x", "x", "e"]},
            {"numerator": [[1, 1, 1, 1]]},
            {"denominator": [[0, 0, 0, 0]]},
            {"direction": "less"},
            {"direction": 1},
            {"order": 0},
            {"budget": True},
            {"depth": 7},
            {"fan": 13},
            {"extra": 1},
            {"mode": "model"},
        ):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                m.study(load("contrast") | patch)
        with self.assertRaises(ValueError):
            m.observe(saved("ellipse"), {"mode": "model"})
        with self.assertRaises(ValueError):
            m.study(load("trio") | {"order": 12})

    def test_physical(self):
        z = saved("demo")
        self.assertEqual(z["winner"]["weights"], [0, 0, 1])
        self.assertEqual(z["winner"]["curve"], [["1", "-53", "240"], ["3", "-16", "-60"]])
        self.assertEqual(z["penalty"]["accepted"]["coefficient"], 12)
        self.assertEqual(z["penalty"]["rejected"]["report"]["at"], [3, 0, 1, "109/1232"])
        independent(z)


class Proofs(unittest.TestCase):
    def test_changed_curve(self):
        for key, val in (
            ("weights", [1, 0, 0]),
            ("coefficients", ["0", "1", "1"]),
            ("curve", [["1"], ["1"]]),
            ("difference", []),
        ):
            z = saved("demo")
            z["winner"][key] = val
            with self.assertRaises(ValueError):
                independent(z)

    def test_bad_slope(self):
        z = saved("demo")
        z["winner"]["monotonicity"]["form"] = []
        with self.assertRaises(ValueError):
            independent(z)
        z = saved("purity")
        a = z["winner"]["monotonicity"]["examples"]
        a["rise"] = a["fall"]
        with self.assertRaises(ValueError):
            independent(z)

    def test_bad_denominator_or_gap(self):
        for k in ("denominator", "gap"):
            z = saved("ellipse")
            t = z[k] if k == "denominator" else z["trace"][-1]["result"]
            t["tree"] = {"leaf": True}
            t["work"]["nodes"] = 1
            with self.assertRaises(ValueError):
                independent(z)
        z = saved("trio")
        z["trace"][-1]["degree"] = 6
        with self.assertRaises(ValueError):
            independent(z)

    def test_bad_penalty(self):
        z = saved("demo")
        z["penalty"]["rejected"]["report"]["at"][-1] = "1"
        with self.assertRaises(ValueError):
            independent(z)
        z = saved("demo")
        z["penalty"]["accepted"]["report"]["tree"]["left"]["weight"] = "17"
        with self.assertRaises(ValueError):
            independent(z)

    def test_invalid_report(self):
        for key in ("trace", "axes", "degree", "status", "input", "winner", "denominator"):
            z = saved("contrast")
            z[key] = None
            with self.assertRaises(ValueError):
                m.audit(z)
        z = saved("source")
        z["trace"][0]["result"]["work"]["probes"] += 1
        with self.assertRaises(ValueError):
            tradeoff_lean.certificate(z)

    def test_optional_tables(self):
        z = saved("census")
        self.assertEqual(z["rows"], 18379)
        self.assertEqual(z["max_s"], z["max_r"])
        self.assertEqual(z["at_least_one_over_190_from_lower_endpoints"], 108)
        self.assertGreater(Q(z["min_slack"]["slack"]), Q("2.65"))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / "minima.csv").write_text("tamper\n")
            with self.assertRaises(ValueError):
                list(read(path, "minima.csv"))

    def test_lean(self):
        for key in inputs():
            r = saved(key)
            proof = tradeoff_lean.certificate(r)
            self.assertEqual(proof, (EX / (key + ".lean")).read_text())
            self.assertNotIn("sorry", proof)
            self.assertEqual("theorem optimal" in proof, r["status"] == "optimal")
            self.assertEqual("theorem attained" in proof, r["status"] == "optimal")
            self.assertEqual("theorem physical" in proof, key == "demo")
            if key == "demo":
                self.assertIn("Tradeoff.fromSign edge price", proof)
                self.assertIn("Tradeoff.fromSlice edge price", proof)
                self.assertIn("¬ GaugeCurve.Price c", proof)
            if key == "purity":
                self.assertIn("theorem rise", proof)
                self.assertIn("theorem fall", proof)

    def test_flow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/tradeoff.json").read_text())
        self.assertEqual(m.replay(OUT / "weight.json"), z["results"]["weight"])
        ElementTree.parse(OUT / "window.svg")

    def test_cli(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(m.main([str(EX / "demo.toml")]), 0)
            self.assertEqual(m.main(["--audit", str(OUT / "ellipse.json")]), 0)
            self.assertEqual(
                m.main(["--resume", str(OUT / "purity.json"), "--read", str(EX / "weight.toml")]), 0
            )
        self.assertIn("12 + 143 r < s < 16", out.getvalue())
        self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
        self.assertIn("Условный минимум", out.getvalue())
