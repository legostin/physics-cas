import contextlib
import io
import json
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import (
    commands,
    copies,
    copies_lean,
    copy_check,
    copy_discover,
    lab,
    workflow,
)
from research.copies_checks import cube, directions
from research.copies_figure import K, distance, figure
from research.copies_inputs import CASES, EX, FLOW, OUT, load


def run(mode, **kwargs):
    return copies.audit(copies.study(dict(mode=mode, **kwargs)))


class Copies(unittest.TestCase):
    def test_discover(self):
        row = run("discover")
        pairs = [(r["rank"], r["monomials"], len(r["new"])) for r in row["search"]]
        self.assertEqual(pairs, [(6, 6, 0), (21, 21, 0), (49, 56, 7)])
        self.assertEqual(len(row["wedges"]), 10)
        self.assertEqual(len(row["laws_from_wedges"]["rows"]), 7)
        for k in ("wedges_from_laws", "laws_from_wedges", "search"):
            alt = deepcopy(row)
            if k == "search":
                alt[k][-1]["new"][0][0][0] += 1
            else:
                alt[k]["coefficients"][0][0] = "5"
            with self.assertRaises(ValueError):
                copy_discover.verify(alt)
            with self.assertRaises(ValueError):
                copies_lean.certificate(alt)

    def test_aliases(self):
        for good, bad in (("null", "triple"), ("axial", "blind")):
            a, b = (copies.audit(copies.study(load(k))) for k in (good, bad))
            self.assertTrue(a["single"])
            self.assertFalse(b["single"])
            self.assertEqual(a["quadratic"], b["quadratic"])
            self.assertEqual(a["cubic"], b["cubic"])
            self.assertTrue(a["passes_scalar_test"] and b["passes_scalar_test"])
            self.assertTrue(all(p == ["0", "0"] for p in a["cubic_values"]))
            self.assertTrue(any(p != ["0", "0"] for p in b["cubic_values"]))
        self.assertFalse(copies.study(load("general"))["passes_scalar_test"])
        zero = run("tensor", electric=[[0] * 3] * 3)
        self.assertTrue(zero["single"])
        self.assertIsNone(zero["witness"]["pivot"])

    def test_substitution(self):
        first = run("discover")
        second = copies.observe(first, load("coarse"))
        old = deepcopy(second)
        self.assertEqual(second["status"], "undecided")
        self.assertEqual(copies.observe(second, {"bits": 48})["status"], "excluded")
        contact = copies.observe(second, {"n": "10/3", "absolute_sq": "17/18", "bits": 4})
        self.assertEqual(second, old)
        self.assertNotIn("error", contact["input"])
        self.assertEqual(contact["status"], "compatible")
        self.assertEqual(contact["distance_sq"], ["17/18"] * 2)
        self.assertEqual(copies.observe(contact, load("just_below"))["status"], "excluded")
        self.assertNotIn("absolute_sq", copies.observe(contact, {"error": 0})["input"])
        for parent, extra in (
            (first, None),
            (first, {}),
            (first, load("field")),
            (contact, {"mode": "field"}),
            (second, {"boost": -1}),
        ):
            with self.assertRaises(ValueError):
                copies.observe(parent, extra)

    def test_wave(self):
        for d, n in ((0, 0), (0, 1), ([1, 1], 0)):
            row = run("wave", d=d, n=n, absolute_sq=0)
            self.assertTrue(row["single"])
            self.assertEqual(row["branch"], "perfect")
            self.assertEqual(row["distance_sq"], ["0", "0"])
            self.assertEqual(row["status"], "compatible")
        for b, status in (("1/2", "compatible"), (1, "excluded"), (2, "compatible")):
            row = run("wave", d=[0, 1], n=-1, error="1/2", boost=b)
            self.assertFalse(row["single"])
            self.assertEqual(row["status"], status)
            self.assertEqual(row["quadratic"], ["-6", "0"])
            self.assertEqual(row["cubic"], ["0", "-6"])
            self.assertIn("Wave.boost", copies_lean.certificate(row))
            lo, hi = map(Q, row["distance_sq"])
            val = distance(float(Q(b) ** 2))
            self.assertAlmostEqual(val**2, float((hi + lo) / (2 * Q(row["norm_sq"]))), places=12)

    def test_switch(self):
        for n, branch in (("0.82994921", "axial"), ("0.82994922", "transverse")):
            r = run("wave", d=1, n=n, bits=64)
            self.assertEqual(r["branch"], branch)
            self.assertAlmostEqual(distance(K), 0.56097941, places=7)
            self.assertLess(distance(float(n)), distance(K))
        for scale in (1, 10, "1/1000"):
            row = run("wave", d=scale, n=scale, error="0.50219")
            self.assertEqual(row["status"], "excluded")
            self.assertEqual(copies.observe(row, {"error": "0.50221"})["status"], "compatible")

    def test_field(self):
        self.assertEqual(run("field", error=1)["intensity"], ["0", "0"])
        self.assertEqual(run("field", error=0, scale="7/3")["intensity"], ["7/6"] * 2)
        l, u = map(Q, run("field", error="3/10")["intensity"])
        self.assertAlmostEqual(float(l), 0.3905625, places=6)
        self.assertLess(u - l, Q(1, 10**12))
        self.assertEqual(run("field", error="99/100", bits=1)["status"], "lower_unresolved")

    def test_tamper(self):
        for k, key, value in (
            ("resolved", "status", "compatible"),
            ("resolved", "distance_sq", ["0", "0"]),
            ("weak", "budget_sq", "8"),
            ("phases", "gap", "0"),
            ("field", "intensity", ["4", "4"]),
            ("triple", "single", True),
            ("axial", "shift", ["9", "1"]),
        ):
            alt = copies.replay(OUT / (k + ".json")) | {key: value}
            for fn in (copies.audit, copy_check.verify, copies_lean.certificate):
                with self.subTest(field=key, check=fn), self.assertRaises(ValueError):
                    fn(alt)
        row = copies.replay(OUT / "complex.json")
        row["witness"]["vector"][1][0] = "78"
        with self.assertRaises(ValueError):
            copy_check.verify(row)
        with self.assertRaises(ValueError):
            copies.replay(OUT / "controls.json")

    def test_reject_bad_data(self):
        base = {"mode": "wave", "d": 1, "n": 1}
        for extra in (
            {"bits": False},
            {"bits": 0},
            {"bits": 129},
            {"boost": 0},
            {"n": [2]},
            {"error": "-1/5"},
            {"boost": "-1"},
            {"error": 0, "absolute_sq": 1},
            {"error": 0, "n": 0, "d": 0},
            {"absolute_sq": -1},
            {"n": [0, 1, 1]},
            {"d": True},
            {"error": 0.1},
            {"boost": "1/0"},
        ):
            with self.assertRaises(ValueError):
                copies.study(base | extra)
        for e in (
            [],
            True,
            [[1]],
            [[1, 0, 0], [0, -1, 0], [0, 0, 1]],
            [[0, 1, 0], [0, 0, 0], [0, 0, 0]],
        ):
            with self.assertRaises(ValueError):
                copies.study({"mode": "tensor", "electric": e})
        for data in (
            [],
            False,
            None,
            {},
            {"mode": "discover", "degree": 5},
            {"mode": "tensor"},
            {"mode": "wave"},
            {"mode": "field", "error": 2},
            {"mode": "field", "error": 0, "scale": 0},
        ):
            with self.assertRaises(ValueError):
                copies.study(data)

    def test_archived(self):
        job = workflow.run(FLOW)
        self.assertEqual(job["results"].keys(), CASES.keys())
        for name, row in job["results"].items():
            path = OUT / (name + ".json")
            self.assertEqual(copies.replay(path), row)
            self.assertTrue(commands.replay_one(path)["ok"])
            proof = copies_lean.certificate(row)
            self.assertIn("#print axioms Generated.constraints", proof)
            self.assertNotIn("sorry", proof)
            self.assertEqual(proof, (EX / (name + ".lean")).read_text())
        self.assertEqual(figure(), (OUT / "distance.svg").read_text())
        ElementTree.parse(OUT / "distance.svg")
        checks = json.loads((OUT / "controls.json").read_text())
        self.assertEqual(checks, {"lines": directions(job["results"]), "tensors": cube()})
        self.assertEqual(checks["tensors"]["counts"]["false_scalar_pass"], 704)
        self.assertEqual(checks["lines"]["input_direction_pairs"], 5096)

    def test_commands(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            a, b, proof = [Path(tmp, s) for s in ("a.json", "b.json", "constraints.lean")]
            self.assertEqual(copies.main([str(EX / "coarse.toml"), "--json", str(a)]), 0)
            self.assertEqual(
                copies.main(
                    [
                        "--resume",
                        str(a),
                        "--read",
                        str(EX / "resolved.toml"),
                        "--json",
                        str(b),
                        "--emit",
                        str(proof),
                    ]
                ),
                0,
            )
            self.assertEqual(copies.main(["--audit", str(b)]), 0)
            self.assertEqual(copies.main(["--replay", str(b)]), 0)
            self.assertEqual(lab.encode(copies.replay(b)), (OUT / "resolved.json").read_text())
            self.assertEqual(proof.read_text(), (EX / "resolved.lean").read_text())
