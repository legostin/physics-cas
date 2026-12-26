import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import commands, levels, levels_laws, levels_lean, workflow
from physics_cas.levels_models import parse
from research.levels_checks import FLOW, LEAN, ROOT
from research.levels_controls import controls
from research.levels_inputs import inputs


def toy():
    return inputs()["example"]


def saved(k):
    return json.loads((ROOT / f"reports/levels/{k}.json").read_text())


def iv(result, k, field="initial"):
    return result[field]["targets"][k]["interval"]


class LevelTests(unittest.TestCase):
    def test_simple(self):
        r = levels.study(toy())
        self.assertEqual(iv(r, "clock")["ends"], ["0", "11"])
        self.assertEqual(iv(r, "motion")["ends"], ["0", "2/3"])

    def test_open_faces(self):
        s = toy()
        del s["observations"]["free"]
        s["targets"]["factor"] = {"ratio": ["b", "a"]}
        r = levels.study(s)
        self.assertEqual(iv(r, "motion"), {"ends": ["-2", "2"], "closed": [False, False]})
        self.assertEqual(iv(r, "clock"), {"ends": ["-11", None], "closed": [False, False]})
        self.assertEqual(iv(r, "factor"), {"ends": ["0", None], "closed": [False, False]})

    def test_forbidden_zero(self):
        s = toy()
        s["observations"]["free"]["band"] = ["0", "0"]
        r = levels.study(s | {"precision": 4})
        self.assertEqual(r["status"], "inconsistent")
        self.assertEqual(r["initial"]["tolerance"]["status"], "impossible")
        self.assertEqual(r["initial"]["core"]["names"], ["free"])

    def test_inconsistent_pair(self):
        s = toy()
        s["observations"]["wrong"] = {"ratio": ["b", "a"], "band": ["3", "5"]}
        r = levels.study(s | {"precision": 16})
        self.assertEqual(r["initial"]["core"]["names"], ["free", "wrong"])
        fit = r["initial"]["tolerance"]
        self.assertLess(Q(fit["excluded"]), Q(5, 3))
        self.assertGreaterEqual(Q(fit["feasible"]), Q(5, 3))

    def test_large_rescale(self):
        s = toy()
        s["observations"]["offset"] = {"ratio": ["c", "a"], "band": [10**8 - 1, 10**8 + 1]}
        r = levels.study(s | {"precision": 50})
        t = r["initial"]["tolerance"]
        self.assertLess(Q(t["excluded"]), 10**8 - 1)
        self.assertGreaterEqual(Q(t["feasible"]), 10**8 - 1)

    def test_nonattained_threshold(self):
        s = toy()
        s["observations"]["free"]["band"] = [-2, 0]
        r = levels.study(s | {"precision": 12})
        t = r["initial"]["tolerance"]
        self.assertEqual(r["status"], "inconsistent")
        self.assertEqual(Q(t["excluded"]), 1)
        self.assertGreater(Q(t["feasible"]), 1)

    def test_centers(self):
        r = levels.study(toy() | {"precision": 50})
        self.assertEqual(r["initial"]["tolerance"]["status"], "centers")

    def test_arbitrary_ratio(self):
        s = toy()
        s["targets"]["custom"] = {
            "numerator": {"b": 1, "a": -1},
            "denominator": {"a": 1, "b": 1},
            "scale": "2",
        }
        r = levels.study(s)
        self.assertEqual(iv(r, "custom"), iv(r, "motion"))
        self.assertIn(["custom", "motion"], [l["keys"] for l in r["laws"]])

    def test_constant_readout(self):
        s = toy()
        s["targets"]["custom"] = {"numerator": {"b": -2}, "denominator": {"b": 1}}
        r = levels.study(s)
        self.assertEqual(iv(r, "custom")["ends"], ["-2", "-2"])
        self.assertEqual(r["laws"][0]["keys"], ["custom"])
        self.assertEqual(r["laws"][0]["initial"]["range"], ["-2", "-2"])

    def test_joint_refutation(self):
        r = levels.study(toy())
        for k, v in inputs()["conflict"]["opened"].items():
            self.assertEqual(levels.observe(r, {"opened": {k: v}})["status"], "retained")
        fail = levels.observe(r, inputs()["conflict"])
        self.assertEqual(fail["after"]["core"]["names"], ["fixed", "clock", "motion"])
        self.assertEqual(fail["status"], "refuted")
        self.assertTrue(any(l.get("after", {}).get("excludes") for l in fail["laws"]))

    def test_order(self):
        r = levels.study(toy() | {"order": 0})
        self.assertEqual(r["laws"], [])
        self.assertEqual(r["initial"], levels.study(toy())["initial"])

    def test_rubidium_identities(self):
        r = saved("rubidium")
        p = parse(r["input"])
        self.assertEqual(len(r["laws"]), 11)
        for x in product((Q(1), Q(2), Q(7, 5)), repeat=4):
            y = {k: v.value(x) for k, v in p.forms.items()}
            for law in r["laws"]:
                self.assertEqual(levels_laws.evaluate(law["terms"], y)[0], 0)
                hint = law.get("initial", {})
                if "range" in hint:
                    lo, hi = map(Q, hint["range"])
                    a, b = map(Q, iv(r, hint["target"])["ends"])
                    self.assertTrue(lo <= a <= b <= hi)

    def test_singular_denominator(self):
        law = {"terms": [["1", ["x", "y"]], ["1", ["y"]]], "keys": ["x", "y"]}
        self.assertNotIn("range", levels_laws.box(law, {"x": (-Q(1), Q(2))}))

    def test_determinant_sign(self):
        r = saved("rubidium")
        cycle = next(d for d in r["laws"] if d["keys"] == ["r1", "r2", "r3", "r4"])
        self.assertEqual(len(cycle["terms"]), 8)
        self.assertEqual(cycle["terms"][0], [str(4 * 10**20), ["r1"]])
        self.assertFalse(cycle["initial"]["excludes"])

    def test_calibration_scaling(self):
        m = toy()
        initial = levels.study(m)
        m["states"] = {k: str(Q(x) * Q(7, 19)) for k, x in m["states"].items()}
        self.assertEqual(initial["forms"], levels.study(m)["forms"])

    def test_bad_inputs(self):
        for part in [
            {"reference": "no"},
            {"states": {"a": "3", "b": "2", "c": "6"}},
            {"lines": {"a": ["b", "c"]}},
            {"states": {"a": "0", "b": "2", "c": "6"}},
            {"lines": {"first": ["b", "b"]}},
            {"precision": True},
            {"precision": 97},
            {"order": 8},
            {"extra": 1},
            {"joint_laws": "yes"},
            {"opened": {}},
            {"observations": {}},
            {"opened": {"clock": ["2", "1"]}},
            {"opened": {"free": ["1", "1"]}},
            {"targets": {"fixed": {"eta": ["b", "a"]}}},
        ]:
            with self.subTest(part=part), self.assertRaises(ValueError):
                levels.study(toy() | part)

    def test_bad_readings(self):
        for row in [
            {"eta": ["c", "c"]},
            {"eta": ["z", "a"]},
            {"ratio": ["b", "a"], "scale": -1},
            {"drift": ["b", "c"], "eta": ["a", "c"]},
            {"denominator": {}, "numerator": {}},
            {"denominator": {"a": -1, "b": 2}, "numerator": {"a": 1}},
            {"eta": ["a", "c"], "band": [0, 1]},
            {"drift": ["first", "no"]},
        ]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                levels.study(toy() | {"targets": {"bad": row}})

    def test_resumption(self):
        s = toy()
        r = levels.study(s)
        first = levels.observe(r, {"opened": {"motion": [0, 0]}})
        self.assertEqual(iv(first, "clock", "after")["ends"], ["0", "0"])
        second = levels.observe(first, {"opened": {"clock": [0, 0]}})
        self.assertEqual(second, levels.study(s | {"opened": {"motion": [0, 0], "clock": [0, 0]}}))
        for bad in ({"opened": {"motion": [0, 0]}}, {"opened": {}}, {"opened": {"lost": [0, 1]}}):
            with self.assertRaises(ValueError):
                levels.observe(first, bad)
        fail = levels.observe(r, inputs()["conflict"])
        with self.assertRaises(ValueError):
            levels.observe(fail, inputs()["possible"])

    def test_tampering(self):
        r = saved("example")
        r["laws"][0]["terms"][0][0] = "42"
        with self.assertRaises(ValueError):
            levels_lean.certificate(r)

    def test_independent_vertices(self):
        checks = json.loads((ROOT / "reports/levels/controls.json").read_text())
        cases = {k: saved(k) for k in checks["vertices"]}
        self.assertEqual(controls(cases), checks)
        self.assertEqual(sum(x["vertices"] for x in checks["vertices"].values()), 52)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            out = Path(tmp) / "saved.json"
            lean = Path(tmp) / "proof.lean"
            src = ROOT / "examples/levels"
            self.assertEqual(
                levels.main([str(src / "example.toml"), "--json", str(out), "--emit", str(lean)]), 0
            )
            self.assertEqual(
                levels.main(["--resume", str(out), "--read", str(src / "possible.toml")]), 0
            )
            self.assertEqual(levels.main(["--audit", str(out)]), 0)
            self.assertEqual(levels.main(["--replay", str(out)]), 0)
            self.assertEqual(lean.read_bytes(), (src / "example.lean").read_bytes())
            self.assertTrue(commands.replay_one(out)["ok"])

    def test_certificates(self):
        for name in LEAN:
            self.assertEqual(
                levels_lean.certificate(saved(name)),
                (ROOT / f"examples/levels/{name}.lean").read_text(),
            )

    def test_workflow(self):
        complete = workflow.run(FLOW)
        self.assertEqual(complete, json.loads((ROOT / "reports/workflow/levels.json").read_text()))
