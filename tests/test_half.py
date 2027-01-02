import json
import unittest
from copy import deepcopy
from fractions import Fraction as F
from unittest.mock import patch

from physics_cas import (
    commands,
    copies,
    copies_lean,
    lab,
    paramfit,
    paramfit_lean,
    workflow,
)
from research import kernel
from research.half_checks import OBSERVATIONS, archived, cube, direct, holdout
from research.half_data import measure, samples
from research.half_inputs import EX, FLOW, OUT, load, models, recipe


class HalfPower(unittest.TestCase):
    def test_boundary(self):
        a = copies.study(load("below"))
        self.assertEqual(a["relative_budget_sq"], "49999041/100000000")
        self.assertEqual(a["status"], "can_reject")
        b = copies.observe(a, load("exact"))
        self.assertEqual(b["status"], "always_compatible")
        self.assertNotIn("error", b["input"])
        c = copies.observe(b, load("above"))
        self.assertEqual(c["status"], "always_compatible")
        self.assertEqual(copies.observe(c, {"error": 0})["status"], "can_reject")
        for row in (a, b, c):
            self.assertIn("Half.Covers", copies_lean.certificate(row))
            for key, value in (("sharp_limit_sq", "0"), ("status", "fits"), ("extreme", "")):
                with self.assertRaises(ValueError):
                    copies.audit(row | {key: value})
        for given in (
            {},
            {"error": 1, "error_sq": 1},
            {"error": True},
            {"error_sq": 0.5},
            {"error": -1},
            {"error_sq": "-1/9"},
            {"boost": 1},
        ):
            with self.assertRaises(ValueError):
                copies.study({"mode": "uniform"} | given)

    def test_grid(self):
        r = cube()
        self.assertEqual(r["tested"], 59049)
        self.assertEqual(r["nonzero_extreme"], 96)
        self.assertEqual(r["nonzero_normal"], 1448)
        self.assertEqual(r["nonzero_trace2_zero"], 2080)
        self.assertEqual(r, json.loads((OUT / "controls.json").read_text())["cube"])

    def test_rotations(self):
        for q, c in samples():
            r = measure(q, c)[1]
            for i, x in direct(q, c, F(3, 7)).items():
                self.assertEqual(x, sum(a * F(3, 7) ** j for j, a in enumerate(r[i])))
        for name, minimum in (("wide3", 5), ("wide4", 4)):
            row = paramfit.replay(OUT / (name + ".json"))
            self.assertEqual(row["sparse"]["minimum"], minimum)
            self.assertEqual(row["sparse"]["condition"], ["-1/2", "1"])
            self.assertEqual(row["sparse"]["drop"][0]["indices"], [5, 6, 7, 8])
            self.assertIn("theorem sparsest", paramfit_lean.certificate(row))
            row["sparse"]["minimum"] -= 1
            with self.assertRaises(ValueError):
                paramfit.audit(row)

    def test_all_observations(self):
        paths = models()
        self.assertEqual(recipe(paths), FLOW.read_text())
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (OUT.parent / "workflow/half.json").read_text())
        results = flow["results"]
        for name, (kind, _, data, status) in paths.items():
            with self.subTest(case=name):
                self.assertEqual(load(name), data)
                row = results[name]
                self.assertEqual(row["status"], status)
                self.assertEqual(lab.encode(row), (OUT / f"{name}.json").read_text())
                self.assertTrue(commands.replay_one(OUT / f"{name}.json")["ok"])
                proof = (paramfit_lean if kind == "paramfit" else copies_lean).certificate(row)
                self.assertNotIn("sorry", proof)
                self.assertEqual(proof, (EX / f"{name}.lean").read_text())
        self.assertEqual(holdout(results, 3)["predictions"]["wide4"], 12)
        bad = deepcopy(results)
        bad["wide3"]["solution"][0] = ["2"]
        with self.assertRaises(ValueError):
            holdout(bad, 1)

    def test_kernel_evidence(self):
        for name in OBSERVATIONS:
            report = json.loads((OUT / f"{name}.json").read_text())
            self.assertEqual(archived(name, report), report)
            for k, v in {
                "theorem": "Different",
                "scope": "",
                "module": "PhysicsCAS.Copies",
                "lean": "4",
                "sources": {},
                "axioms": ["sorryAx"],
                "stream": {},
                "checker": "?",
                "verified": [],
                "extra": 0,
            }.items():
                with self.assertRaises(ValueError):
                    archived(name, report | {k: v})
        with patch.object(kernel, "checked", side_effect=AssertionError):
            for module, thm in (
                ("PhysicsCAS.A", "Foo\n#check True"),
                ("../../evil", "Foo"),
                ("Mathlib.Basic", "foo"),
                ("PhysicsCAS.Half", "*"),
            ):
                with self.assertRaises(ValueError):
                    kernel.run(module, thm)
            with self.assertRaises(ValueError):
                kernel.run("PhysicsCAS.Half", "Foo", 0)
