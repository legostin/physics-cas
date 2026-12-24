"""Unknown source strengths, generic rank, strict interval projection and minimax certificates."""

import contextlib
import io
import json
import random
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import coherence, coherence_lean, commands, workflow
from physics_cas.coherence_fit import span, union
from physics_cas.coherence_models import from_revise, parse
from research.coherence_checks import LEAN, NAMES, controls
from research.coherence_inputs import ROOT, design, inputs, triangle

DATA = ROOT / "reports/coherence"
EX = ROOT / "examples/coherence"
FLOW = ROOT / "examples/workflow/coherence.toml"


def saved(k):
    return json.loads((DATA / (k + ".json")).read_text())


def reading(source, name, lo=None, hi=None):
    out = {"source": source, "response": {name: "1"}}
    if lo is not None:
        out["band"] = [str(lo), str(lo if hi is None else hi)]
    return out


def missing():
    return {
        "channels": ["x", "y"],
        "observations": {"Ay": reading("A", "y", 1), "Bx": reading("B", "x", 1)},
        "targets": {"Ax": reading("A", "x")},
    }


def ranges(s):
    return coherence.study(s)["forecasts"]["Ax"]["ranges"]


def interval(lo, hi):
    return span([lo, hi], [lo is not None, hi is not None])


class Exact(unittest.TestCase):
    def test_punctured_line(self):
        s = missing()
        self.assertEqual(
            ranges(s), [span([None, 0], [False, False]), span([0, None], [False, False])]
        )
        self.assertEqual(coherence.study(s | {"tested": {"Ax": ["0", "0"]}})["status"], "refuted")
        self.assertEqual(
            coherence.study(s | {"tested": {"Ax": ["-1/100", "0"]}})["status"], "retained"
        )

    def test_singular_optional_gain(self):
        s = missing()
        s["observations"]["Ay"] = reading("A", "y", 0, 1)
        self.assertEqual(ranges(s), [interval(None, None)])
        s["observations"]["By"] = reading("B", "y", 1)
        self.assertEqual(ranges(s), [interval(0, 1)])

    def test_target_must_switch_off(self):
        s = missing()
        s["observations"]["Ay"] = reading("A", "y", 0)
        s["observations"]["By"] = reading("B", "y", 1)
        self.assertEqual(ranges(s), [interval(0, 0)])

    def test_disconnected(self):
        s = missing()
        s["observations"]["By"] = reading("B", "y", -1, 1)
        self.assertEqual(ranges(s), [interval(None, -1), interval(1, None)])

    def test_negative_gain(self):
        s = missing()
        s["observations"]["By"] = reading("B", "y", -3, -2)
        self.assertEqual(ranges(s), [interval("-1/2", "-1/3")])

    def test_random_against_corners(self):
        rng = random.Random(7)
        for _ in range(20):
            a, b, c = (sorted(rng.sample(range(1, 18), 2)) for _ in range(3))
            if rng.randrange(2):
                c = [-c[1], -c[0]]
            s = missing()
            s["observations"] = {
                "Ay": reading("A", "y", *a),
                "Bx": reading("B", "x", *b),
                "By": reading("B", "y", *c),
            }
            vals = [Q(x * y, z) for x, y, z in product(a, b, c)]
            self.assertEqual(ranges(s), [interval(min(vals), max(vals))])

    def test_no_division_by_a_zero_reading(self):
        s = missing()
        s["observations"]["By"] = reading("B", "y", 0)
        self.assertEqual(coherence.study(s)["status"], "incompatible")
        s["observations"]["Ay"] = reading("A", "y", 0)
        self.assertEqual(ranges(s), [interval(None, None)])

    def test_two_readings_jointly_impossible(self):
        s = missing()
        s["targets"]["twice"] = {"source": "A", "response": {"x": "2"}}
        r = coherence.study(s)
        for name in s["targets"]:
            self.assertEqual(
                coherence.observe(r, {"tested": {name: ["1", "1"]}})["status"], "retained"
            )
        self.assertEqual(
            coherence.observe(r, {"tested": {k: ["1", "1"] for k in s["targets"]}})["status"],
            "refuted",
        )

    def test_merge_endpoints(self):
        a = span([1, 2], [True, False])
        b = span([2, 3], [False, False])
        self.assertEqual(union([b, a]), [a, b])
        self.assertEqual(union([b, interval(2, 2), a]), [span([1, 3], [True, False])])


class Structure(unittest.TestCase):
    def test_triangle_requires_all_sources(self):
        r = coherence.study(triangle())
        target = r["structure"]["current"]["targets"]["Cz"]
        self.assertEqual(
            target["relation"]["terms"], [["1", ["Ax", "By", "Cz"]], ["-1", ["Ay", "Bz", "Cx"]]]
        )
        self.assertEqual(r["forecasts"]["Cz"]["ranges"], [interval("40/3", "40/3")])
        for key in triangle()["observations"]:
            p = triangle()
            p["observations"].pop(key)
            self.assertIn("ambiguity", coherence.study(p)["structure"]["current"]["targets"]["Cz"])

    def test_four_source_cycle(self):
        s = {
            "channels": ["x", "y", "z", "w"],
            "observations": {},
            "targets": {"Dw": reading("D", "w")},
        }
        for key in ("Ax", "Ay", "By", "Bz", "Cz", "Cw", "Dx"):
            s["observations"][key] = reading(key[0], key[1], 1)
        r = coherence.study(s)
        self.assertEqual(r["structure"]["current"]["targets"]["Dw"]["relation"]["degree"], 4)
        self.assertEqual(r["forecasts"]["Dw"]["ranges"], [interval(1, 1)])

    def test_unneeded_reference_drops_out(self):
        s = missing()
        s["targets"] = {"copy": reading("A", "y")}
        r = coherence.study(s)
        relation = r["structure"]["current"]["targets"]["copy"]["relation"]
        self.assertEqual(relation["terms"], [["1", ["Ay"]], ["-1", ["copy"]]])

    def test_identical_zero(self):
        obs = {"source": "A", "response": {"x": "0"}}
        s = {
            "channels": ["x"],
            "observations": {"zero": obs | {"band": ["0", "0"]}},
            "targets": {"again": obs},
        }
        r = coherence.study(s)
        self.assertEqual(r["structure"]["current"]["rank"], 0)
        self.assertEqual(r["structure"]["minimax"]["selected"]["worst"], "0")

    def test_ambiguous_worlds(self):
        p = parse(inputs()["sources"])
        example = saved("sources")["structure"]["current"]["targets"]["optical"]["ambiguity"]
        for k, r in (p.observations | p.targets).items():
            a, b = [
                sum(Q(v) * Q(x) for v, x in zip(example[label], r.band.row, strict=True))
                for label in ("base", "shifted")
            ]
            self.assertEqual(a == b * Q(example["gains"][r.source]), k in p.observations)

    def test_robust_and_generic_differ(self):
        r = coherence.study(inputs()["sources"])["structure"]
        self.assertEqual(r["selected"]["add"], ["gAl", "gTi"])
        self.assertEqual(r["minimax"]["selected"]["finite"], 0)

    def test_robust_design_and_cost_tie(self):
        s = missing()
        s["probes"] = {
            k: reading("A", "x") | {"error": e, "cost": c}
            for k, e, c in [("cheap", "1", 1), ("fine", "0.1", 2), ("extra", "0.1", 3)]
        }
        r = coherence.study(s)["structure"]
        self.assertEqual(r["selected"]["add"], ["cheap"])
        self.assertEqual(r["minimax"]["selected"]["add"], ["fine"])
        self.assertEqual(r["minimax"]["selected"]["worst"], "1/10")

    def test_multi_target_scaled(self):
        s = missing()
        s["targets"]["By"] = reading("B", "y")
        s["probes"] = {
            "one": reading("A", "x") | {"error": "1"},
            "two": reading("B", "y") | {"error": "3"},
        }
        s.update(budget=1, scales={"Ax": "1", "By": "6"})
        r = coherence.study(s)
        self.assertEqual(r["structure"]["minimax"]["selected"]["add"], ["two"])
        b = coherence.observe(r, {"readings": {"one": ["0", "2"]}})
        self.assertEqual(b["input"]["budget"], 0)
        self.assertEqual(b["structure"]["minimax"]["selected"]["finite"], 1)

    def test_validation(self):
        for patch in (
            {"budget": False},
            {"scales": {"Ax": "0"}},
            {"channels": ["x", "x"]},
            {"tested": {"other": ["1", "1"]}},
            {"probes": {"u": reading("A", "x")}},
            {"probes": {"u": reading("A", "x") | {"error": "-1"}}},
            {"targets": {"Ay": reading("A", "y")}},
            {"observations": {"r": reading("A", "x", 2, 1)}},
        ):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                parse(missing() | patch)

    def test_no_reopening(self):
        s = missing()
        s.update(budget=1, probes={k: reading("A", "x") | {"error": "1"} for k in ["a", "b"]})
        r = coherence.study(s)
        more = {"readings": {"a": ["0", "0"]}}
        for bad in (
            {"readings": {"a": ["0", "3"]}},
            {"tested": {}},
            {"readings": {"a": ["0", "0"], "b": ["0", "0"]}},
        ):
            with self.assertRaises(ValueError):
                coherence.observe(r, bad)
        with self.assertRaises(ValueError):
            coherence.observe(coherence.observe(r, more), more)


class Integration(unittest.TestCase):
    def test_revise_export(self):
        prior = json.loads((ROOT / "reports/revise/learn.json").read_text())
        cfg = inputs()["edges"]
        self.assertEqual(from_revise(prior, cfg), saved("edges")["input"])
        with self.assertRaises(ValueError):
            from_revise(prior, cfg | {"states": {"n": ["1"]}})
        prior["results"]["TW"]["sparse"]["directions"][0][0][0] = "1"
        with self.assertRaises(ValueError):
            from_revise(prior, cfg)

    def test_transfer_reveals_only_a_contrast(self):
        r = saved("edges")
        self.assertEqual(r["forecasts"]["delta361"]["ranges"], [interval(None, None)])
        b = coherence.observe(r, inputs()["mock"])
        self.assertEqual(b, saved("mock"))
        self.assertEqual(b["structure"]["current"]["targets"]["delta361"]["relation"]["degree"], 1)

    def test_physics_controls(self):
        self.assertEqual(controls({k: saved(k) for k in NAMES}), saved("controls"))
        self.assertEqual(
            coherence.study(design(budget=1))["structure"]["minimax"]["selected"]["add"],
            ["Ti_PtRh"],
        )

    def test_frozen_clock(self):
        doc = saved("galaxy")
        self.assertNotIn("tested", doc["input"])
        self.assertEqual(coherence.observe(doc, inputs()["clock"])["forecasts"], doc["forecasts"])

    def test_audit_and_cli(self):
        with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()):
            path = Path(folder) / "r.json"
            self.assertEqual(coherence.main([str(EX / "triangle.toml"), "--json", str(path)]), 0)
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(coherence.main(["--audit", str(path)]), 0)
            d = json.loads(path.read_text())
            d["structure"]["current"]["targets"]["Cz"]["relation"]["degree"] = 2
            path.write_text(json.dumps(d))
            self.assertFalse(commands.replay_one(path)["ok"])
            with self.assertRaises(ValueError):
                coherence_lean.certificate(d)

    def test_workflow_restart(self):
        prior = workflow.run(FLOW, through="galaxy")
        self.assertNotIn("checked", prior["results"])
        r = workflow.run(FLOW, through="checked", prior=prior)
        self.assertEqual(r["results"]["checked"], saved("checked"))

    def test_proof_sources(self):
        for k in LEAN:
            self.assertEqual(coherence_lean.certificate(saved(k)), (EX / (k + ".lean")).read_text())
