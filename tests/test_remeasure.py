"""Noisy common actions, closures, algebraic prediction and decision before disclosure."""

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import commands, orbit, orbit_lean, workflow
from physics_cas.orbit_bands import readings
from physics_cas.orbit_cuts import limit
from physics_cas.orbit_models import parse
from research.coherence_inputs import ROOT
from research.remeasure_checks import LEAN
from research.remeasure_controls import controls
from research.remeasure_inputs import inputs, three

EX = ROOT / "examples/remeasure"
DATA = ROOT / "reports/remeasure"
FLOW = ROOT / "examples/workflow/remeasure.toml"


def saved(name):
    return json.loads((DATA / (name + ".json")).read_text())


def study(spec):
    return orbit.study(spec)["intervals"]


def contains(pieces, x):
    for part in pieces:
        a, b = part["ends"]
        l, h = part["closed"]
        if (a is None or x > Q(a) or x == Q(a) and l) and (
            b is None or x < Q(b) or x == Q(b) and h
        ):
            return True
    return False


class CommonSourceTests(unittest.TestCase):
    def test_solve_three(self):
        r = study(inputs()["toy"])
        self.assertEqual(r["exact"], ["clock"])
        self.assertEqual(r["inner"]["clock"], [{"ends": ["19/4", "63/8"], "closed": [True, True]}])
        self.assertEqual(r["outer"], r["inner"])
        self.assertTrue(r["sources"]["A"]["branches"][0]["segments"])

    def test_observed_formula(self):
        law = study(inputs()["toy"])["laws"]["clock"][0]
        self.assertEqual(law["denominator"], {"b": "1", "a": "-1"})
        self.assertEqual(law["projection"], {"a": "-1"})
        self.assertEqual(law["difference"], {"c": "1", "a": "-1"})
        self.assertEqual(law["range"], ["4/5", "6/5"])
        self.assertTrue(law["safe"])

    def test_scaled_rows(self):
        s = three((2, 2), (-6, -6), (15, 15))
        for name, k in (("b", "-2"), ("c", "3")):
            s["coupled"]["table"]["observations"][name]["response"]["x"] = k
        ans = study(s)
        self.assertEqual(ans["laws"]["clock"][0]["denominator"], {"a": "-1", "b": "-1/2"})
        self.assertEqual(ans["inner"]["clock"][0]["ends"], ["6", "6"])

    def test_zero_reference(self):
        r = study(inputs()["missing"])
        self.assertEqual(r["inner"]["clock"][0]["ends"], ["0", "0"])
        self.assertEqual(r["exact"], ["clock"])
        self.assertTrue(
            any(t.get("models") and t["zero"] == "A" for t in r["sources"]["A"]["branches"])
        )

    def test_zero_other_source(self):
        r = study(three((-2, -2), (0, 0), (1, 1)))
        self.assertTrue(contains(r["inner"]["clock"], Q(-3)))

    def test_negative_reference(self):
        r = study(three((-2, -2), (-1, -1), (1, 1)))
        self.assertTrue(contains(r["inner"]["clock"], Q(-6)))

    def test_all_sources_optional(self):
        r = study(inputs()["blind"])
        self.assertFalse(r["laws"]["clock"][0]["safe"])
        self.assertFalse(r["laws"]["clock"][0]["secant"])
        self.assertTrue(r["sources"]["A"]["zero_model"])
        self.assertEqual(r["inner"]["clock"][0]["ends"], [None, None])

    def test_dependency_conflict(self):
        self.assertEqual(study(inputs()["impossible"])["status"], "incompatible")

    def test_unproved_is_not_exclusion(self):
        # g=1, x=1, y=4 fits. Even an inconclusive witness search must retain 4 outside.
        r = study(three((1, 2), (1, 2), (5, 5)))
        self.assertIn(r["status"], ("unresolved", "forecast"))
        self.assertTrue(contains(r["outer"]["clock"], Q(4)))

    def test_box_covers_real_actions(self):
        for x, y, g in product((-1, 0, 2), repeat=3):

            def interval(v):
                return (Q(v) - Q(1, 8), Q(v) + Q(1, 8))

            s = three(interval(g * x), interval((g + x) * x), interval((g + y) * x))
            r = study(s)
            self.assertTrue(contains(r["outer"]["clock"], Q(g * y)), (x, y, g))

    def test_outward_rounding(self):
        for b in (Q(1, 3), Q(-7, 11)):
            ends, _ = limit([((Q(1),), b), ((Q(-1),), -b)], (Q(1),), None)
            self.assertLessEqual(ends[0], b)
            self.assertGreaterEqual(ends[1], b)

    def test_joint_test_uses_one_model(self):
        s = inputs()["toy"]
        targets = s["coupled"]["table"]["targets"]
        targets["copy"] = targets["clock"].copy()
        first = orbit.study(s)
        out = orbit.observe(first, {"tested": {"clock": ["5", "5"], "copy": ["7", "7"]}})
        self.assertEqual(out["intervals"]["status"], "refuted")
        self.assertEqual(out["intervals"]["inner"], first["intervals"]["inner"])

    def test_different_reference_per_target(self):
        s = three((2, 2), (3, 3), (5, 5))
        s["coupled"]["table"]["targets"]["other"] = {"source": "B", "response": {"y": "1"}}
        r = study(s)
        self.assertTrue(contains(r["outer"]["other"], 9))
        self.assertTrue(contains(r["outer"]["clock"], 6))
        self.assertEqual(set(r["sources"]), {"A", "B"})

    def test_input_guards(self):
        for extra in (
            {"bands": {"a": ["-5", "5"]}},
            {"bands": {"bad": ["0", "0"]}},
            {"bands": {"a": ["2", "1"]}},
            {"exact": {}},
            {"repeat": {}},
            {"tested": {}},
            {"repeat": {"target": "clock", "errors": {"a": "1"}}},
        ):
            with self.assertRaises(ValueError):
                study(inputs()["toy"] | extra)

    def test_probe_budget_and_width(self):
        s = saved("survey")["input"]
        s["coupled"]["table"]["budget"] = 2
        with self.assertRaises(ValueError):
            readings(parse(s), s["bands"])
        s["coupled"]["table"]["budget"] = 3
        with self.assertRaises(ValueError):
            readings(parse(s), s["bands"] | {"labTi": ["0", "421"]})

    def test_no_revision_after_disclosure(self):
        report = orbit.study(inputs()["toy"])
        answer = orbit.observe(report, {"tested": {"clock": ["6", "6"]}})
        self.assertEqual(answer["intervals"]["status"], "retained")
        with self.assertRaises(ValueError):
            orbit.observe(answer, {"narrow": {"a": ["2", "2"]}})


class RemeasureTests(unittest.TestCase):
    def test_winner_precedes_answer(self):
        r = saved("plan")
        self.assertEqual(r["input"]["bands"], saved("survey")["input"]["bands"])
        self.assertNotIn("tested", r["input"])
        plan = r["intervals"]["repeat"]
        self.assertEqual(plan["best"], "Ti_TA6V")
        for k, trial in plan["candidates"].items():
            if k == plan["best"]:
                self.assertLess(Q(trial["upper"]), Q("0.006129"))
                self.assertLess(Q(trial["formulas"]["0"]), Q("0.006129"))
            else:
                self.assertGreater(Q(trial["lower"]), Q("0.0671"))

    def test_silent_direction_survives(self):
        r = orbit.study(inputs()["blind"] | {"repeat": {"target": "clock", "errors": {"c": "0"}}})
        self.assertEqual(r["intervals"]["repeat"]["status"], "unbounded")

    def test_tied_repeats(self):
        s = three((2, 2), (3, 3), (4, 6))
        t = s["coupled"]["table"]
        t["observations"]["twin"] = t["observations"]["c"].copy()
        r = study(s | {"repeat": {"target": "clock", "errors": {"c": "1/2", "twin": "1/2"}}})
        self.assertEqual(r["repeat"]["status"], "unresolved")

    def test_repeat_intersection(self):
        r = orbit.study(inputs()["toy"])
        other = orbit.observe(r, {"narrow": {"b": ["3", "4"]}})
        self.assertEqual(other["input"]["bands"], {"b": ["3", "31/10"]})
        self.assertEqual(r["input"]["bands"], {})

    def test_invalid_repeat_answers(self):
        p = saved("plan")
        for value in (
            {"sunTi": ["43", "44"]},
            {"bad": ["0", "0"]},
            {"sunTi": ["0", "0"]},
            {"be_ti": ["0", "0"], "sunTi": ["0", "0"]},
        ):
            with self.assertRaises(ValueError):
                orbit.observe(p, {"narrow": value})

    def test_new_signal_breaks_symmetry(self):
        self.assertNotIn("optical", saved("six")["intervals"]["laws"])
        self.assertNotIn("optical", saved("normal")["intervals"]["laws"])
        self.assertTrue(saved("chosen")["intervals"]["laws"]["optical"][0]["safe"])
        self.assertEqual(saved("chosen")["intervals"]["exact"], ["optical"])

    def test_unresolved_vs_incompatible(self):
        self.assertEqual(saved("rejected")["intervals"]["status"], "refuted")
        self.assertEqual(saved("retained")["intervals"]["status"], "retained")

    def test_independent_checks(self):
        data = json.loads((ROOT / "reports/workflow/remeasure.json").read_text())
        self.assertEqual(controls(data["results"]), saved("controls"))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()):
            path = Path(folder) / "example.json"
            self.assertEqual(orbit.main([str(EX / "toy.toml"), "--json", str(path)]), 0)
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(orbit.main(["--replay", str(path)]), 0)
            self.assertEqual(orbit.main(["--audit", str(path)]), 0)

    def test_tampering(self):
        r = saved("toy")
        r["intervals"]["laws"]["clock"][0]["range"][0] = "0"
        with self.assertRaises(ValueError):
            orbit.audit(r)

    def test_resume(self):
        prefix = workflow.run(FLOW, through="plan")
        self.assertNotIn("chosen", prefix["results"])
        self.assertEqual(
            workflow.run(FLOW, prior=prefix),
            json.loads((ROOT / "reports/workflow/remeasure.json").read_text()),
        )

    def test_certificates(self):
        for name in LEAN:
            self.assertEqual(orbit_lean.certificate(saved(name)), (EX / f"{name}.lean").read_text())
