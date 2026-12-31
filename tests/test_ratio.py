import contextlib
import io
import json
import unittest
from fractions import Fraction as Q
from itertools import product
from random import Random
from xml.etree import ElementTree

from physics_cas import lab, ratio, ratio_check, ratio_cones, ratio_lean, workflow
from physics_cas.ceiling_cones import value
from research.ratio_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def independent(r):
    ratio_check.verify(r, ratio.parse(r["input"]))


class Search(unittest.TestCase):
    def test_sharp(self):
        for key, expected in (
            ("pair", "2"),
            ("two", "2"),
            ("triple", "3"),
            ("shift", "3"),
            ("demo", "104"),
        ):
            r = saved(key)
            self.assertEqual(r["status"], "sharp")
            self.assertEqual(r["lower"]["factor"], expected)
            self.assertEqual(len(r["lower"]["path"]["curves"]), 2)
            independent(r)

    def test_endpoint(self):
        for bounds in ([104, 104], [104, 108], [99, 104]):
            z = ratio.study(load("demo") | {"bounds": bounds})
            self.assertEqual(z["status"], "sharp")
            self.assertIsNone(z["upper"])
        for key, s in (("above", "upper_bound"), ("below", "lower_bound")):
            self.assertEqual(ratio.observe(saved("demo"), load(key))["status"], s)

    def test_tilt(self):
        for key, k in (("fine", 8), ("tilted", 152)):
            r = saved(key)
            self.assertEqual(r["status"], "bracket")
            lo = Q(r["lower"]["factor"])
            hi = Q(r["upper"]["ratio"])
            self.assertLess(lo * lo, k)
            self.assertGreater(hi * hi, k)
            self.assertLessEqual(hi - lo, Q(r["input"]["step"]))
        self.assertGreater(saved("tilted")["lower"]["tree"]["ray"][2], 10**6)

    def test_orthant(self):
        # x=0 is allowed, E is strictly positive.
        z = ratio.study(
            load("pair") | {"axes": ["x", "d"], "prices": [3], "forms": [[[4, 1, 0], [-1, 0, 1]]]}
        )
        self.assertEqual(z["upper"]["at"], [0, "1"])
        self.assertEqual(z["upper"]["ratio"], "0")
        independent(z)

    def test_empty(self):
        for rows in ([[1, 0, 0, 1]], [[0, 0, 0, 1]], [[1, 1, 0, 0], [-1, 1, 0, 0]]):
            z = ratio.study(load("pair") | {"forms": [rows]})
            self.assertEqual(z["status"], "lower_bound")
            self.assertNotIn("path", z["lower"])
            self.assertIsNone(z["upper"])
            independent(z)

    def test_constant_mix(self):
        for k, weight in (("two", "1/2"), ("shift", "2/5")):
            self.assertEqual(saved(k)["lower"]["tree"], {"weight": weight})
        for i in (0, 1):
            a = load("two")
            a["forms"] = [a["forms"][i]]
            self.assertEqual(ratio.study(a | {"bounds": [2, 2]})["status"], "upper_bound")

    def test_interval(self):
        self.assertIsNone(ratio_cones.interval(({1: -1, 2: 1}, {1: 1, 2: -2})))
        self.assertEqual(ratio_cones.interval(({1: -1, 2: 1}, {1: 2, 2: -2})), (Q(1, 3), Q(1, 3)))
        self.assertEqual(ratio_cones.simplest(Q(58, 100), Q(601, 1000)), Q(3, 5))

    def test_fractions(self):
        rand = Random(114)
        for _ in range(250):
            lo, hi = sorted(Q(rand.randrange(251), 250) for _ in range(2))
            x = ratio_cones.simplest(lo, hi)
            self.assertTrue(lo <= x <= hi)
            for d in range(1, x.denominator):
                self.assertGreater(-((-lo * d) // 1), hi * d)

    def test_substitution(self):
        for key in ("demo", "pair", "shift", "two", "triple"):
            p = ratio.parse(saved(key)["input"])
            n = p.start + 3 * p.step
            for f, g in zip(p.forms, p.pull(n), strict=True):
                for pt in product((0, 1, 3), repeat=p.size):
                    e = (p.score(pt[:-1]) + pt[-1]) / (n - p.floor)
                    self.assertEqual(value(g, pt), value(f, pt[:-1] + (e,)))

    def test_exhaustion(self):
        z = saved("limited")
        self.assertEqual(z["status"], "unresolved")
        self.assertEqual(z["lower"]["factor"], "1037/10")
        self.assertEqual(z["upper"]["factor"], "522/5")
        self.assertEqual(z["trace"][-1]["status"], "unresolved")
        z = saved("blank")
        self.assertIsNone(z["lower"])
        self.assertIsNone(z["upper"])
        self.assertEqual(z["trace"][0]["work"]["rays"], 0)
        self.assertEqual(ratio.observe(z, {"budget": 1200})["status"], "sharp")

    def test_invalid(self):
        for opts in (
            {"bounds": [48, 53]},
            {"bounds": [52, 51]},
            {"bounds": [60]},
            {"bounds": [52, 10**9]},
            {"bounds": [True, 100]},
            {"step": "3"},
            {"step": 0},
            {"step": "2/0"},
            {"step": 0.5},
            {"order": 0},
            {"order": True},
            {"depth": 8},
            {"budget": -1},
            {"operator": "<="},
            {"mode": "shift"},
        ):
            with self.subTest(opts=opts), self.assertRaises(ValueError):
                ratio.study(load("demo") | opts)
        for opts in (
            {"axes": ["x", "x", "e"]},
            {"axes": ["x", "a()", "e"]},
            {"floor": True},
            {"prices": [1, 0]},
            {"prices": [2]},
            {"prices": [1, -1]},
            {"forms": []},
            {"forms": [[]]},
            {"forms": load("pair")["forms"] + load("two")["forms"][:1]},
            {"forms": load("two")["forms"] * 2},
            {"forms": [[[1, 0, 0, 7]]]},
            {"forms": [[[1, 1, 0, 0], [-2, 0, 0, 2]]]},
        ):
            with self.subTest(opts=opts), self.assertRaises(ValueError):
                ratio.study(load("pair") | opts)
        with self.assertRaises(ValueError):
            ratio.observe(saved("demo"), {"mode": "form"})


class Proofs(unittest.TestCase):
    def test_wrong_mix(self):
        z = saved("demo")
        z["lower"]["tree"]["right"]["right"]["weight"] = "0"
        with self.assertRaises(ValueError):
            independent(z)
        z = saved("two")
        z["lower"]["tree"]["weight"] = "1/3"
        with self.assertRaises(ValueError):
            independent(z)

    def test_wrong_split(self):
        for ray in (
            [2, 0, 1, 4],
            [0, 2, 2, 1],
            [0, 3, -1, 2],
            [0, 2, 4, 0],
            [0, 2, 8, 2],
            [0, 2, 4, True],
        ):
            z = saved("demo")
            z["lower"]["tree"]["ray"] = ray
            with self.subTest(ray=ray), self.assertRaises(ValueError):
                independent(z)

    def test_wrong_path(self):
        for key, val in (
            ("curves", [["0", "-2", "-1"]] * 2),
            ("energy", "1"),
            ("vertex", [4, 1, 1]),
        ):
            z = saved("demo")
            z["lower"]["path"][key] = val
            with self.assertRaises(ValueError):
                independent(z)

    def test_wrong_witness(self):
        for key, val in (
            ("point", [0, 0, 0, 0]),
            ("at", [3, 0, 1, "1/9"]),
            ("ratio", "1"),
            ("values", ["0", "0"]),
        ):
            z = saved("above")
            z["upper"][key] = val
            with self.assertRaises(ValueError):
                independent(z)

    def test_reject_tamper(self):
        for key in ("input", "trace", "format", "lower", "status", "upper", "degree", "axes"):
            z = saved("demo")
            z[key] = None
            with self.assertRaises(ValueError):
                ratio.audit(z)
        z = saved("limited")
        z["trace"][0]["index"] = 1
        with self.assertRaises(ValueError):
            ratio_lean.certificate(z)

    def test_physical(self):
        p = saved("controls")
        self.assertEqual(p["quadratic_cuts"], p["two_linear_cuts"])
        self.assertEqual(p["quadratic_cuts"], {"proved": 400, "witness": 400})
        self.assertEqual(p["path_t_positive"]["Z"], "-3 t")
        self.assertTrue(p["winding_loss_and_first_variations"])

    def test_lean(self):
        for k in inputs():
            r = saved(k)
            s = ratio_lean.certificate(r)
            self.assertEqual(s, (EX / (k + ".lean")).read_text())
            self.assertNotIn("sorry", s)
            self.assertEqual(
                "theorem physical" in s, r["input"]["mode"] == "model" and r["lower"] is not None
            )
            self.assertEqual("theorem sharp" in s, r["status"] == "sharp")
            self.assertEqual("theorem upper" in s, r["upper"] is not None)
            if k == "demo":
                self.assertIn("Ratio.fromSlice lower", s)
                self.assertIn("Ratio.fromSign lower", s)
                self.assertIn("¬ Ratio.Holds m", s)
            if k == "blank":
                self.assertIn("theorem sample0", s)

    def test_workflow(self):
        r = workflow.run(FLOW)
        self.assertEqual(lab.encode(r), (ROOT / "reports/workflow/ratio.json").read_text())
        self.assertEqual(ratio.replay(OUT / "shift.json"), r["results"]["shift"])
        ElementTree.parse(OUT / "cones.svg")

    def test_cli(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(ratio.main(["--audit", str(OUT / "two.json")]), 0)
            self.assertEqual(ratio.main([str(EX / "demo.toml")]), 0)
            self.assertEqual(
                ratio.main(["--resume", str(OUT / "pair.json"), "--read", str(EX / "fine.toml")]), 0
            )
        self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
        self.assertIn("104 × V < 𝒟", out.getvalue())
        self.assertIn("Ширина интервала 1/10000", out.getvalue())
