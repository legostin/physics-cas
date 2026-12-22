"""Chiral consistency, projections and parametric force comparisons."""

import json
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

from physics_cas import anomalies, exchange, screening
from physics_cas.lab import encode
from physics_cas.materials import atom
from research.currents_checks import (
    CASES,
    EXAMPLES,
    coefficients,
    controls,
    experiment,
    verify_window,
)

REPORTS = EXAMPLES.parents[1] / "reports/currents"


def result(name):
    return exchange.experiment(experiment(name)).report


class CurrentsTests(unittest.TestCase):
    def test_equations(self):
        names, eq = anomalies.equations(experiment("singlets")["currents"]["fermions"])
        l, q, a, b, d, e, u = names
        self.assertEqual(eq["weak"], 9 * q + 3 * l)
        self.assertEqual(eq["color"], 6 * q - 3 * u - 3 * d)
        self.assertEqual(eq["Y2X"], 18 * q - 144 * u - 36 * d + 54 * l - 108 * e)
        self.assertEqual(eq["YX2"], 18 * q**2 - 36 * u**2 + 18 * d**2 - 18 * l**2 + 18 * e**2)
        self.assertEqual(eq["gravity"], 18 * q + 6 * l - 9 * d - 9 * u - 3 * e - 2 * a - b)

    def test_background_anomalies_and_input_domains(self):
        for patch in [
            {"weak": 2},
            {"color": 3},
            {"y": 1},
            {"y": True},
            {"y": 0.0},
            {"hand": "X"},
            {"color": 2},
            {"copies": 0},
        ]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                anomalies.equations({"f": {"hand": "L", "y": 0, **patch}})

    def test_chiral_and_vectorlike_singlets(self):
        for name, dim in [("zero", 0), ("one", 0), ("two", 1)]:
            r = result(name)
            (branch,) = r["currents"]["branches"]
            self.assertEqual(branch["dimension"], dim)
            self.assertEqual(len(branch["invisible"]), dim)
            self.assertFalse(r["images"][0]["vector_map"])
        self.assertEqual(result("two")["currents"]["branches"][0]["invisible"][0][2:4], ["1", "-1"])

    def test_different_operators_same_projection(self):
        r = result("singlets")
        self.assertEqual(len(r["images"]), 1)
        self.assertEqual(r["images"][0]["vector_map"], [["0", "1"]])
        c = r["currents"]
        a, b = sorted(c["branches"], key=lambda x: x["operators"]["diracA"]["degree"])
        self.assertEqual(a["lifts"][0][2:4], ["-1", "-1"])
        self.assertEqual(b["lifts"][0][2:4], ["-4", "5"])
        self.assertEqual(c["contrasts"][0]["different_degrees"], ["diracA", "diracB"])
        self.assertEqual(b["operators"]["diracB"]["insertions"], {"chi": -2})
        self.assertIsNone(b["operators"]["majoranaA"]["degree"])
        data = experiment("singlets")
        data["currents"]["degree"] = 1
        branches = exchange.experiment(data).report["currents"]["branches"]
        self.assertTrue(any(t["operators"]["diracB"]["degree"] is None for t in branches))

    def test_chart_and_exceptional_line(self):
        c = result("independent")["currents"]
        self.assertEqual((c["status"], c["projection_status"]), ("PARAMETRIZED", "COMPLETE"))
        self.assertEqual(len(c["branches"]), 4)
        chart = c["chart"]
        self.assertEqual(chart["parameters"], ["z1", "z2"])
        self.assertEqual(chart["denominator"], "-6*z1**2 - 6*z1*z2 - 6*z2**2")
        self.assertEqual(chart["numerator"], "-3*z1**2*z2 - 3*z1*z2**2")
        for x, y in [(0, 0), (1, -1), (-4, -4), (7, 2), (-1, 9)]:
            l = F(x * y * (x + y), 2 * (x * x + x * y + y * y)) if x or y else F(-1)
            charges = [
                sum(F(a) * v for a, v in zip(row, [l, x, y], strict=True))
                for row in zip(*chart["basis"], strict=True)
            ]
            self.assertEqual(charges[0], l)
            a, b, c = charges[2:5]
            self.assertEqual(a + b + c, 3 * l)
            self.assertEqual(a**3 + b**3 + c**3, 3 * l**3)

    def test_partial_projection_separate_from_charge_classification(self):
        data = {
            "channels": ["p"],
            "currents": {
                "fermions": {k: {"hand": "R", "y": 0} for k in "abcde"},
                "vector": {"p": "a"},
            },
        }
        c = exchange.experiment(data).report["currents"]
        self.assertEqual(c["status"], "PARTIAL")
        self.assertTrue(c["unresolved"])
        self.assertEqual(c["projection_status"], "PARTIAL")
        data["currents"]["vector"]["p"] = "a+b+c+d+e"
        self.assertEqual(
            exchange.experiment(data).report["currents"]["projection_status"], "COMPLETE"
        )

    def test_flavor_images_not_mixed(self):
        r = result("flavors")
        self.assertEqual(len(r["currents"]["branches"]), 3)
        self.assertEqual(len(r["images"]), 2)
        self.assertEqual([i["vector_map"] for i in r["images"]], [[["1", "0"]], []])
        self.assertEqual(r["currents"]["contrasts"][0]["different_degrees"], ["em", "et"])

    def test_no_visible_current_still_checks_data(self):
        data = experiment("two")
        data.update(
            composition={"X": {"p": "1", "n": "0"}, "Y": {"p": "0", "n": "1"}},
            observations={"test": {"source": "X", "ratio": ["X", "Y"], "band": ["2", "3"]}},
        )
        item = exchange.experiment(data).report["images"][0]["samples"][0]
        self.assertEqual(item["status"], "NO_VISIBLE_CURRENT")
        self.assertFalse(item["baseline_compatible"])
        data["observations"]["test"]["source"] = "unknown"
        with self.assertRaises(ValueError):
            exchange.experiment(data)

    def test_operator_must_vanish_on_whole_branch(self):
        data = {
            "channels": ["p"],
            "currents": {
                "fermions": {
                    k: {"hand": hand, "y": 0} for k, hand in zip("abcd", "LRLR", strict=True)
                },
                "vertices": ["a-b", "c-d"],
                "vector": {"p": "a"},
                "operators": {"mass": "a+c"},
                "insertions": {"s": "a"},
            },
        }
        (branch,) = exchange.experiment(data).report["currents"]["branches"]
        self.assertEqual(len(branch["invisible"]), 1)
        self.assertIsNone(branch["operators"]["mass"]["degree"])

    def test_bad_charge_or_mass(self):
        for source in ["a+1", "a*b", "a/a", "1/(a+b)"]:
            data = experiment("singlets")
            data["currents"]["vertices"].append(source)
            with self.subTest(source=source), self.assertRaises(ValueError):
                exchange.experiment(data)
        for source in ["p+phi*n", "1+phi", "1+phi*n^2", "1+phi/n", "1+phi*p*k^7"]:
            data = experiment("binding")
            data["scalar"]["mass"] = source
            with self.subTest(source=source), self.assertRaises(ValueError):
                exchange.experiment(data)

    def test_derivatives_and_distinct_sectors(self):
        data = experiment("singlets")
        data["scalar"] = {"mass": "1+s*p+s^2*n", "fields": ["s"]}
        data.update(
            composition={"A": {"p": "2", "n": "1"}, "B": {"p": "1", "n": "1"}},
            observations={"test": {"source": "A", "difference": ["A", "B"], "band": ["-1", "1"]}},
        )
        r = exchange.experiment(data).report
        self.assertEqual(r["scalar_map"], [["1", "0"]])
        m = r["images"][0]
        self.assertEqual(m["matching"]["generic"]["common"], 0)
        self.assertEqual(m["samples"][0]["coordinates"], {"scalar": ["s0"], "vector": ["v0"]})
        self.assertEqual(m["samples"][0]["charges"]["A"], {"s0": "2", "v0": "1"})

    def test_materials(self):
        self.assertEqual(atom(1, 1)["coulomb"], 0)
        self.assertEqual(atom(8, 4)["coulomb"], sp.Rational(5775, 10000000))
        r = result("binding")
        self.assertEqual(r["bodies"]["Earth"][2], "9322163167/5469100000000")
        self.assertEqual(r["bodies"]["Sun"][2], "24253/396000000")


class ScreeningTests(unittest.TestCase):
    def test_rank_specialization(self):
        k = sp.Symbol("k")
        s = sp.Matrix([k, k * (k * k - 2)])
        v = sp.Matrix([1, 0])
        r = screening.matching(s, v, k)
        self.assertEqual(r["generic"]["common"], 0)
        events = {e["factor"]: e for e in r["events"]}
        self.assertEqual(events["k"]["scalar"], 0)
        self.assertEqual(events["k"]["common"], 0)
        self.assertEqual(events["k**2 - 2"]["common"], 1)
        self.assertEqual(len(events["k**2 - 2"]["roots"]), 2)

    def test_line(self):
        k = sp.Symbol("k")

        def intervals(*tests):
            return screening.line(list(enumerate(tests)), k)["intervals"]

        self.assertEqual(intervals(-1, 0), [{"lower": None, "upper": None}])
        self.assertEqual(intervals(1), [])
        self.assertEqual(intervals(k * k + 1), [])
        self.assertEqual(len(intervals((k * k - 2) ** 2)), 2)
        (single,) = intervals((k - 1) ** 2, 1 - k, k - 1)
        self.assertEqual(single["lower"], single["upper"])
        self.assertEqual(single["lower"]["isolate"], ["1", "1"])
        (tiny,) = intervals(1 - k, k - 1 - sp.Rational(1, 10**40))
        self.assertNotEqual(tiny["lower"], tiny["upper"])

    def test_windows_and_proof(self):
        image = result("binding")["images"][0]
        for key in ("matching", "body_matching"):
            self.assertEqual(image[key]["events"][0]["roots"], ["0"])
        w = image["windows"]
        self.assertEqual(w["unbounded"]["singleton_proof"]["value"], "0")
        (cell,) = w["1/1000000"]["intervals"]
        self.assertTrue(-0.000760 < float(F(cell["lower"]["isolate"][0])) < -0.000759)
        self.assertTrue(0.000644 < float(F(cell["upper"]["isolate"][1])) < 0.000645)
        self.assertEqual(len(w["1/1000000000000"]["intervals"]), 2)

    def test_pure_vector_and_fixed_baseline(self):
        data = experiment("binding")
        data["observations"] = {"x": {"source": "Earth", "eta": ["H", "D"], "band": ["-2", "2"]}}
        data["scalar"].update(thresholds=["1/1000"], samples=["0"])
        w = exchange.experiment(data).report["images"][0]["windows"]
        self.assertTrue(w["1/1000"]["pure_vector"])
        data["observations"]["x"]["band"] = ["0", "1"]
        with self.assertRaises(ValueError):
            exchange.experiment(data)

    def test_controlled_changes(self):
        earth = result("earth")["images"][0]["windows"]["unbounded"]["intervals"]
        self.assertEqual(len(earth), 2)
        self.assertEqual(earth[0]["lower"]["isolate"], ["-2789241000000/9322163167"] * 2)
        extended = result("extended")["images"][0]
        self.assertEqual(extended["matching"]["generic"]["common"], 1)
        self.assertEqual(extended["samples"][0]["mediators"]["status"], "UNBOUNDED")

    def test_independent_check_detects_missing_interval(self):
        r = result("binding")
        w = r["images"][0]["windows"]["1/1000000000000"]
        w["intervals"].pop()
        with self.assertRaises(ArithmeticError):
            verify_window(list(coefficients(r)), "1/1000000000000", w)

    def test_replay_and_tampering(self):
        runs = {}
        for name in CASES:
            run = exchange.replay(REPORTS / f"{name}.json")
            self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())
            runs[name] = run.report
        self.assertEqual(controls(runs), json.loads((REPORTS / "controls.json").read_text()))
        r = runs["singlets"]
        r["currents"]["branches"][0]["lifts"][0][0] = "0"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "wrong.json"
            path.write_text(encode(r))
            with self.assertRaises(ValueError):
                exchange.replay(path)
