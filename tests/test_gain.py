import json
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product

from physics_cas import commands, copies, copies_lean, copy_check, lab, workflow
from physics_cas.copy_summary import magnitude
from research.gain_checks import OBSERVATIONS, archived, scan, stress
from research.gain_inputs import CASES, EX, FLOW, OUT, load, recipe, summary


def solve(p, x, y, **options):
    return copies.audit(copies.study(summary(p, x, y) | options))


class Gain(unittest.TestCase):
    def test_existence(self):
        for p, x, y in ((1, 1, 1), (1, 2, 0), (-1, 0, 0), ([1, 2], [-9, -4], 0), ([0, 4], 3, 4)):
            row = solve(p, x, y, error=2)
            self.assertEqual(row["status"], "inconsistent")
            self.assertFalse(row["compatible_exists"] or row["excluded_exists"])
            self.assertIsNone(row["maximum_sq"])
        r = solve([-1, 0], [-1, 0], [0, 1])
        self.assertEqual(r["status"], "always_compatible")
        self.assertEqual(r["maximum_sq"]["bounds"], ["0", "0"])
        self.assertEqual(r["maximum_sq"]["subtract_sqrt"], "0")

    def test_all_corners(self):
        for u, v in product(([-8, -6], [-3, 1], [2, 4], [0, 0]), repeat=2):
            row = solve([6, 14], u, v, error="1/2")
            self.assertEqual(row["status"], "ambiguous")
            l, h = map(Q, row["maximum_sq"]["bounds"])
            best = min(x * x + y * y for x in range(u[0], u[1] + 1) for y in range(v[0], v[1] + 1))
            self.assertEqual(int(row["corner_abs_sq"]), best)
            self.assertLessEqual((28 - 4 * h) ** 2, best)
            self.assertGreaterEqual((28 - 4 * l) ** 2, best)

    def test_boundary(self):
        for args, expected in (
            ({"error_sq": "19/48"}, "always_compatible"),
            ({"absolute_sq": "19/4"}, "always_compatible"),
            ({"error": "1/2", "absolute_sq": "7/4"}, "always_compatible"),
            ({"error": "1/2", "absolute_sq": "1.749999999999999999999"}, "ambiguous"),
            ({"error": 2}, "always_compatible"),
        ):
            row = solve([10, 12], [-5, -3], [4, 7], **args)
            self.assertEqual(row["status"], expected)
            self.assertEqual(row["maximum_sq"]["bounds"], ["19/4"] * 2)

    def test_irrational_rounding_independent(self):
        x = copies.audit(copies.study(load("near")))
        y = copies.observe(x, load("far"))
        self.assertEqual(x["maximum_sq"], y["maximum_sq"])
        self.assertEqual(x["status"], "ambiguous")
        self.assertEqual(y["status"], "always_compatible")
        for row in (x, y):
            for bits in (1, 8, 128):
                self.assertEqual(copies.observe(row, {"bits": bits})["status"], row["status"])
        self.assertEqual(magnitude(Q(4, 25), 1), (Q(2, 5),) * 2)
        a, b = magnitude(Q(3), 80)
        self.assertEqual(b - a, Q(1, 2**80))
        self.assertTrue(a * a < 3 < b * b)

    def test_invalid(self):
        for bad in (
            {"mode": "summary"},
            {"power": None},
            {"power": [1, 0]},
            {"power": []},
            {"real": 0.1},
            {"imag": True},
            {"error_sq": -1},
            {"absolute_sq": -3},
            {"error": 1, "error_sq": 1},
            {"bits": 0},
            {"bits": 129},
            {"bits": False},
            {"extra": False},
            {"real": ["1/0", 3]},
        ):
            d = summary(12, 1, 1) | bad
            if bad == {"mode": "summary"}:
                d = bad
            with self.subTest(d=d), self.assertRaises(ValueError):
                copies.study(d)
        axis = copies.study(load("complete"))
        with self.assertRaises(ValueError):
            copies.observe(axis, {"mode": "summary", "power": 0})

    def test_forget(self):
        a, b = [copies.study(load(k)) for k in ("complete", "wave")]
        self.assertNotEqual(a["single"], b["single"])
        self.assertEqual(a["cubic"], b["cubic"])
        u, v = [copies.observe(r, {"mode": "summary"}) for r in (a, b)]
        self.assertEqual(u, v)
        self.assertEqual(u["input"], summary("22", "6", "0"))
        self.assertEqual(u["maximum_sq"]["bounds"], ["19/2"] * 2)
        self.assertEqual(copies.observe(u, {"error_sq": "1/2"})["status"], "always_compatible")

    def test_modified_reports(self):
        r = solve(2, 1, -1)
        for key, v in (
            ("corner_trace", ["0", "1"]),
            ("status", "inconsistent"),
            ("corner_abs_sq", "1"),
            ("allowance", {}),
            ("compatible_exists", False),
            ("excluded_exists", False),
        ):
            with self.assertRaises(ValueError):
                copies_lean.certificate(r | {key: v})
        for k, v in (("bounds", ["0", "2"]), ("constant", "1/2"), ("subtract_sqrt", "2")):
            bad = deepcopy(r)
            bad["maximum_sq"][k] = v
            with self.assertRaises(ValueError):
                copy_check.verify(bad)

    def test_upper_hull(self):
        (low,) = scan(1)["upper"]
        (high,) = scan(2)["upper"]
        self.assertEqual((low["slope"], low["intercept"]), ("0", "1/4"))
        self.assertEqual((high["slope"], high["intercept"]), ("-1/4", "1/2"))
        self.assertGreater(stress(low, 3)["violations"], 0)
        self.assertEqual(stress(high, 3)["violations"], 0)

    def test_records(self):
        for name in OBSERVATIONS:
            row = json.loads((OUT / f"{name}.json").read_text())
            self.assertEqual(archived(name, row), row)
            for k, v in (("module", "PhysicsCAS.Half"), ("sources", {}), ("stream", {})):
                with self.assertRaises(ValueError):
                    archived(name, row | {k: v})
        self.assertEqual(recipe(), FLOW.read_text())
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (OUT.parent / "workflow/gain.json").read_text())
        for name, (_, data, status) in CASES.items():
            row = copies.replay(OUT / f"{name}.json")
            self.assertEqual(row, flow["results"][name])
            self.assertEqual(row["status"], status)
            self.assertEqual(load(name), data)
            self.assertTrue(commands.replay_one(OUT / f"{name}.json")["ok"])
            self.assertEqual(copies_lean.certificate(row), (EX / f"{name}.lean").read_text())
