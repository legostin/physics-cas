"""Shared uncertain response coefficients, exact conditional design and observable synthesis."""

import contextlib
import io
import json
import random
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import calibrate as c
from physics_cas import calibrate_lean, coherence, commands, workflow
from physics_cas.calibrate_fit import cones
from physics_cas.calibrate_models import from_coherence, parse
from physics_cas.calibrate_span import realize
from research.calibrate_checks import LEAN, NAMES, controls
from research.calibrate_inputs import inputs, physics, toy
from research.coherence_inputs import ROOT

DATA = ROOT / "reports/calibrate"
EX = ROOT / "examples/calibrate"
FLOW = ROOT / "examples/workflow/calibrate.toml"


def saved(k):
    return json.loads((DATA / f"{k}.json").read_text())


def simple(g="1/2", value="2"):
    s = toy()
    s["table"].pop("probes")
    s["table"]["observations"]["direct"]["band"] = [value, value]
    s["modes"]["gain"]["effect"] = {"direct": g}
    return s


def plan(r):
    d = r["design"]
    return d["plans"][d["optimal"][0]]


class Fit(unittest.TestCase):
    def test_disconnected(self):
        r = c.study(simple("2"))
        self.assertEqual(r["forecasts"]["signal"]["ranges"], [[None, "-2"], ["2/3", None]])
        self.assertEqual(c.observe(r, {"tested": {"signal": ["0", "0"]}})["status"], "refuted")

    def test_zero_gain(self):
        r = c.study(simple("1", "0"))
        self.assertEqual(r["forecasts"]["signal"]["ranges"], [[None, None]])
        self.assertEqual(c.observe(r, {"tested": {"signal": ["-9", "-9"]}})["status"], "retained")

    def test_zero_driver(self):
        r = c.study(simple("2") | {"bounds": {"x": ["0", "0"]}})
        self.assertEqual(r["status"], "incompatible")
        self.assertTrue(all("conflict" in b for b in r["fit"]))

    def test_shared_vs_independent(self):
        s = simple()
        obs = s["table"]["observations"]
        obs["extra"] = obs["direct"] | {"band": ["4", "4"]}
        g = s["modes"]["gain"]
        g["effect"]["extra"] = "1/2"
        self.assertEqual(c.study(s)["status"], "incompatible")
        g["effect"].pop("extra")
        s["modes"]["other"] = {"driver": {"x": "-2"}, "effect": {"extra": "-1/4"}}
        self.assertEqual(len(list(cones(parse(s)))), 2)
        self.assertEqual(c.study(s)["forecasts"]["signal"]["ranges"], [["8/3", "4"]])

    def test_two_goals_tested_together(self):
        s = simple()
        goals = s["table"]["targets"]
        goals["other"] = goals["signal"]
        r = c.study(s)
        a = {"signal": ["2", "2"]}
        b = {"other": ["3", "3"]}
        for d, status in [(a, "retained"), (b, "retained"), (a | b, "refuted")]:
            self.assertEqual(c.observe(r, {"tested": d})["status"], status)

    def test_calibrated_target(self):
        s = simple()
        s["modes"]["gain"]["effect"]["signal"] = "1/2"
        r = c.study(s)
        self.assertEqual(r["forecasts"]["signal"]["ranges"], [["2", "2"]])
        self.assertEqual(plan(r)["worst"], "0")
        self.assertTrue(r["alternative"]["recover"]["signal"]["matches"])

    def test_many_scalar_gains(self):
        rng = random.Random(845)
        for _ in range(16):
            x = Q(rng.choice([-5, -1, 1, 2, 3]), rng.randint(1, 10))
            g = Q(rng.randint(1, 9), 10)
            low, high = sorted([x / (1 - g), x / (1 + g)])
            r = c.study(simple(str(g), str(x)))
            self.assertEqual(r["forecasts"]["signal"]["ranges"], [[str(low), str(high)]])
            self.assertEqual(plan(r)["worst"], str((high - low) / 2))

    def test_optional_sources(self):
        s = simple()
        obs = s["table"]["observations"]
        obs["direct"]["source"] = "extra"
        with self.assertRaises(ValueError):
            parse(s)
        obs["direct"]["band"] = ["0", "2"]
        with self.assertRaises(ValueError):
            parse(s)
        s.pop("modes")
        r = c.study(s)
        self.assertEqual(r["forecasts"]["signal"]["ranges"], [[None, None]])
        self.assertIn("escape", plan(r)["targets"]["signal"])

    def test_bad_options(self):
        for patch in [
            {"extra": 1},
            {"modes": None},
            {"modes": {"a": {"driver": {"x": "0"}, "effect": {"direct": "1"}}}},
            {"bounds": {"x": ["2", "1"]}},
            {"bounds": {"y": ["0", "0"]}},
            {"modes": {"a": {"driver": {"x": "1"}, "effect": {"other": "2"}}}},
        ]:
            with self.assertRaises(ValueError):
                parse(simple() | patch)
        s = toy()
        s["table"]["probes"]["repeat"]["source"] = "other"
        with self.assertRaises(ValueError):
            parse(s)


class Design(unittest.TestCase):
    def test_repeat_is_useless(self):
        r = c.study(toy())
        d = r["design"]
        self.assertEqual(d["selected"]["add"], ["mirror"])
        self.assertEqual([p["worst"] for p in d["plans"]], ["4/3", "1/20", "4/3"])
        self.assertEqual(
            r["uniform"]["selected"]["bound"]["signal"]["weights"],
            {"direct": "1/2", "mirror": "1/2"},
        )

    def test_witness_decodes_both_worlds(self):
        r = c.study(toy())
        target = plan(r)["targets"]["signal"]
        e = target["example"]
        for i, k in enumerate(("first", "second")):
            x = Q(e[k]["parameters"][0])
            t = Q(e[k]["calibration"]["gain"])
            self.assertTrue(abs(t) <= 1 and x * (1 + t / 2) == 2)
            self.assertLessEqual(abs(x * (1 - t / 2) - Q(e["centers"]["mirror"])), Q(1, 10))
            self.assertEqual(str(x), e["values"][i])
        a, b = map(Q, e["values"])
        self.assertEqual(a - b, 2 * Q(target["radius"]))

    def test_opposite_cones(self):
        r = c.study(simple("2") | {"bounds": {"x": ["-4", "4"]}})
        d = plan(r)["targets"]["signal"]
        self.assertEqual(d["radius"], "4")
        self.assertEqual(d["example"]["values"], ["4", "-4"])
        self.assertIn("blind", r["uniform"]["all"]["bound"]["signal"])

    def test_conditional_bound_vs_uniform(self):
        r = c.study(simple())
        self.assertEqual(plan(r)["worst"], "4/3")
        self.assertIn("blind", r["uniform"]["all"]["bound"]["signal"])
        measured = r["alternative"]["recover"]["signal"]
        self.assertEqual(measured["products"], {"gain": "1/2"})
        self.assertEqual(measured["radius"], "0")
        self.assertFalse(measured["matches"])

    def test_offset_avoids_kernels(self):
        s = simple()
        s["table"]["channels"] = ["x", "y"]
        s["modes"]["gain"]["driver"] = {"x": "1", "y": "-1"}
        s["modes"]["extra"] = {"driver": {"x": "2", "y": "-1"}, "effect": {"signal": "-1"}}
        item = realize(parse(s), tuple(map(Q, [1, 1, 2, 5])), None)
        for sign, w in zip([1, -1], item["worlds"], strict=True):
            x, y = map(Q, w["parameters"])
            t = w["calibration"]
            self.assertEqual(Q(t["extra"]) * (2 * x - y), 2 * sign)
            self.assertEqual(Q(t["gain"]) * (x - y), 5 * sign)
            self.assertTrue(all(abs(Q(z)) <= 1 for z in t.values()))

    def test_budget_and_width(self):
        r = c.study(toy())
        for data in [
            {"repeat": ["1", "2"]},
            {"mirror": ["1", "2"]},
            {"mirror": ["1", "1"], "repeat": ["2", "2"]},
        ]:
            with self.assertRaises(ValueError):
                c.observe(r, {"readings": data})
        new = c.observe(r, inputs()["mirror"])
        self.assertEqual(new["input"]["table"]["budget"], 0)
        self.assertIn("mirror", r["input"]["table"]["probes"])
        self.assertEqual(plan(new)["worst"], "1/20")

    def test_terminal(self):
        tested = c.observe(c.study(toy()), inputs()["test"])
        with self.assertRaises(ValueError):
            c.observe(tested, inputs()["mirror"])

    def test_ties_and_scaling(self):
        s = toy()
        t = s["table"]
        t["probes"]["extra"] = t["probes"]["mirror"]
        s["modes"]["gain"]["effect"]["extra"] = "-1/2"
        t["targets"]["second"] = t["targets"]["signal"]
        t["scales"] = {"signal": "2", "second": "1/4"}
        r = c.study(s)
        self.assertEqual(r["design"]["optimal"], [1, 2])
        self.assertEqual(plan(r)["worst"], "1/5")
        self.assertEqual(plan(r)["finite"], 2)

    def test_analytic_escape_away_from_origin(self):
        s = simple()
        t = s["table"]
        t["channels"].append("y")
        t["targets"]["signal"]["response"] = {"y": "1"}
        s["modes"]["gain"]["driver"]["y"] = "-2"
        s["bounds"] = {"x": ["1", "1"]}
        r = c.study(s)
        d = plan(r)["targets"]["signal"]["escape"]
        x, y, z = map(Q, d["start"])
        self.assertEqual(x + z / 2, 2)
        self.assertGreaterEqual(2 * y - x, abs(z))
        self.assertEqual(d["ray"], ["0", "1", "0"])

    def test_product_escape(self):
        s = simple("1", "0")
        d = plan(c.study(s))["targets"]["signal"]
        self.assertIn("ray", d["branches"][-1])

    def test_nominal_limit(self):
        t, _ = physics()
        old = coherence.study(t)
        new = c.study(from_coherence(old, {}))
        self.assertEqual(
            new["design"]["selected"]["worst"], old["structure"]["minimax"]["selected"]["worst"]
        )


class Integration(unittest.TestCase):
    def test_study(self):
        self.assertEqual(controls({k: saved(k) for k in NAMES}), saved("controls"))

    def test_workflow_roundtrip(self):
        start = workflow.run(FLOW, through="mass")
        self.assertEqual(
            workflow.run(FLOW, prior=start),
            workflow.replay(ROOT / "reports/workflow/calibrate.json"),
        )

    def test_proof_sources(self):
        for name in LEAN:
            self.assertEqual(
                calibrate_lean.certificate(saved(name)), (EX / (name + ".lean")).read_text()
            )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            p = Path(tmp) / "out.json"
            self.assertEqual(c.main([str(EX / "toy.toml"), "--json", str(p)]), 0)
            self.assertEqual(c.main(["--audit", str(p)]), 0)
            self.assertEqual(c.main(["--resume", str(p), "--read", str(EX / "mirror.toml")]), 0)
            self.assertTrue(commands.replay_one(p)["ok"])

    def test_forgery(self):
        for key in ("rows", "fit", "shifts", "forecasts", "design", "uniform", "alternative"):
            r = c.study(toy())
            r[key] = None
            with self.assertRaises(ValueError):
                c.audit(r)
