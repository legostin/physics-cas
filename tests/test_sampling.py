import contextlib
import copy
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, lab, sampling, sampling_check, sampling_lean, workflow
from research.sampling_checks import controls
from research.sampling_inputs import CASES, EX, FLOW, OUT, load


def plan(d, error, **kw):
    return sampling.audit(sampling.study(dict(degree=d, error=error, **kw)))


class Sampling(unittest.TestCase):
    def test_rank(self):
        for d in (1, 2, 4, 7, 15, 120, 1000):
            for r in (plan(d, 0), plan(d, f"1/{d + 1}")):
                self.assertEqual(r["lower"], (d + 1) * (d + 2) // 2)
                self.assertEqual(r["upper"], r["lower"])
                self.assertEqual(r["homogeneous_minimum"], d + 1)

    def test_equality(self):
        for d in (1, 2, 4, 11, 200):
            r = sampling.audit(sampling.study({"degree": d, "angle": str(Q(1, 2 * d))}))
            self.assertEqual(r["status"], "impossible")
            for q in (1, 3, 10, 10**9):
                equal = Q(q, 2 * (d * q + 1))
                r = sampling.audit(sampling.study({"degree": d, "angle": str(equal)}))
                self.assertEqual(r["rounds"], q + 1)
                self.assertEqual(r["lower"], max((d + 1) * (d + 2) // 2, d * (q + 1) + 1))
                self.assertLessEqual(r["upper"] - r["lower"], d * (d + 1) // 2)
        self.assertEqual(plan(3, "1/2")["status"], "impossible")
        self.assertEqual(plan(2, "1/2")["rounds"], 2)
        self.assertEqual(plan(1, 1)["status"], "impossible")

    def test_alias(self):
        for d in range(1, 12):
            law = plan(d, 2)["alias"]
            for x, y in [(0, 0), (0, 1), (5, -2), (-1, 3)]:
                v = sum(t["coefficient"] * x ** t["X"] * y ** t["Y"] for t in law["terms"])
                self.assertEqual(v, (complex(x, y) ** d).imag)
            self.assertEqual(law["terms"][0]["coefficient"], d)
        self.assertNotIn("terms", plan(500, 1)["alias"])

    def test_refinement(self):
        for n, status in ((136, "insufficient"), (137, "gap"), (146, "gap"), (147, "sufficient")):
            r = plan(4, "0.38", budget=n)
            self.assertEqual((r["lower"], r["upper"], r["status"]), (137, 147, status))
        exact = plan(4, "0.30")
        prev = copy.deepcopy(exact)
        edge = sampling.observe(exact, {"angle": "1/8"})
        self.assertEqual(exact, prev)
        self.assertEqual(edge["status"], "impossible")
        self.assertEqual(sampling.observe(edge, {"error": "0.30"}), exact)
        for update in (None, {}, {"degree": 2}, {"angle": 0, "error": 1}):
            with self.assertRaises(ValueError):
                sampling.observe(exact, update)

    def test_precision(self):
        r = plan(4, "0.38268343236508977172845998403039886")
        self.assertEqual(r["status"], "precision_limited")
        with self.assertRaises(ValueError):
            sampling_lean.certificate(r)

    def test_bad(self):
        for data in (
            {},
            [],
            None,
            {"degree": 4},
            {"error": "1/3"},
            {"degree": 2, "angle": "0.51"},
            {"degree": 0, "error": 0},
            {"degree": True, "error": 0},
            {"degree": 3, "error": False},
            {"degree": 1, "error": "-1/2"},
            {"degree": 2, "error": 0.01},
            {"degree": 2, "angle": "0.3", "error": "1/3"},
            {"degree": 2, "error": 0, "budget": True},
            {"degree": 2, "error": 0, "budget": -1},
            {"degree": 3, "error": 0, "x": 1},
        ):
            with self.assertRaises(ValueError):
                sampling.study(data)

    def test_alteration(self):
        original = plan(4, "0.38")
        for key in ("upper", "lower", "dimension", "rounds", "homogeneous_minimum"):
            with self.assertRaises(ValueError):
                sampling.audit(original | {key: original[key] + 1})
        for key in ("boundary", "previous", "selected"):
            alt = copy.deepcopy(original)
            alt[key]["x"] = "0"
            for fn in (sampling.audit, sampling_check.verify, sampling_lean.certificate):
                with self.assertRaises(ValueError):
                    fn(alt)
        other = plan(4, "2/5")
        other["alias"]["terms"][0]["coefficient"] = -4
        with self.assertRaises(ValueError):
            sampling_check.verify(other)

    def test_archived(self):
        job = workflow.run(FLOW)
        self.assertEqual(set(job["results"]), set(CASES))
        for name, row in job["results"].items():
            path = OUT / (name + ".json")
            self.assertEqual(row, sampling.replay(path))
            self.assertTrue(commands.replay_one(path)["ok"])
            proof = sampling_lean.certificate(row)
            self.assertEqual((EX / (name + ".lean")).read_text(), proof)
            self.assertNotIn("sorry", proof)
            self.assertIn("#print axioms Generated.constraints", proof)
        self.assertEqual(controls(), json.loads((OUT / "controls.json").read_text()))
        ElementTree.parse(OUT / "budget.svg")

    def test_command(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            a, b = Path(tmp, "first.json"), Path(tmp, "second.json")
            proof = Path(tmp, "proof.lean")
            self.assertEqual(sampling.main([str(EX / "quartic.toml"), "--json", str(a)]), 0)
            self.assertEqual(
                sampling.main(
                    [
                        "--resume",
                        str(a),
                        "--read",
                        str(EX / "near.toml"),
                        "--emit",
                        str(proof),
                        "--json",
                        str(b),
                    ]
                ),
                0,
            )
            self.assertEqual(sampling.main(["--audit", str(b)]), 0)
            self.assertEqual(sampling.main(["--replay", str(b)]), 0)
            self.assertEqual(b.read_text(), lab.encode(plan(4, "0.38", budget=140)))
            self.assertEqual(proof.read_text(), (EX / "near.lean").read_text())
            self.assertEqual(sampling.replay(a)["input"], load("quartic"))
