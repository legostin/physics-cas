import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import commands, lab, shield, vacuum, vacuum_lean, workflow
from physics_cas.shield_fourier import Group, schemes
from physics_cas.vacuum_series import Box, compare, enclose, walks
from research.vacuum_audit import moments
from research.vacuum_checks import KEYS, PROOFS, validate
from research.vacuum_figure import figure
from research.vacuum_inputs import EX, FLOW, OUT, ROOT, load


def saved(key):
    return json.loads((OUT / f"{key}.json").read_text())


class Series(unittest.TestCase):
    def test_moments(self):
        for size in range(1, 13):
            for g in schemes(size):
                rows = [[i, j, *w] for k in range(1, 9) for i, j, w in walks(g, k)]
                self.assertEqual(rows, moments(tuple(g.record()), 8))
                self.assertEqual(min(i + j for i, j, *_ in rows), vacuum.first(g))
                self.assertTrue(all(a * c >= b * b for _, _, a, b, c in rows))

    def test_rank_one_oblique(self):
        g = Group(11, 1, 3)
        r = enclose(g, 4, Box(Q(5), Q(5)), Q(1, 100), Q(16))
        self.assertEqual(r["cells"][0]["leading"], "singular")

    def test_singular_to_stable(self):
        g = Group(10, 1, 4)
        self.assertEqual(walks(g, 4), ((2, 2, (192, 0, 0)),))
        self.assertEqual(walks(g, 5)[-1], (4, 1, (90, -150, 250)))
        for n in (3, 7, 15, 25):
            z = enclose(g, 4, Box(Q(-7), Q(-5)), Q(1, 10**n), Q(29))
            self.assertEqual(z["powers"], [0, 1, 1])
            c = z["cells"][0]
            self.assertEqual(c["leading"], "singular")
            self.assertEqual(c["det_order"], 1)
            self.assertEqual(c["test"], "passes")
            self.assertGreater(Q(c["frequency_ratio_sq_min"]), Q(10 ** (2 * n), 10))
            self.assertLess(Q(c["diagonal_times_ratio_sq_max"]), 1)

    def test_conservative(self):
        z = enclose(Group(2, 1, 1), 2, Box(Q(-3), Q(-3)), Q(1, 2), Q(20))
        self.assertGreater(z["last"], 6)
        self.assertEqual(z["cells"][0]["test"], "open")
        with self.assertRaises(ValueError):
            enclose(Group(2, 1, 1), 3, Box(Q(-3), Q(-3)), Q(1, 10), Q(20))

    def test_interval(self):
        choices = [(a, b) for a in range(-2, 3) for b in range(a, 3)]
        for (a, b), (c, d) in product(choices, repeat=2):
            v = Box(Q(a), Q(b))
            w = Box(Q(c), Q(d))
            r = [x * y for x in range(a, b + 1) for y in range(c, d + 1)]
            self.assertEqual(v * w, Box(min(r), max(r)))
            self.assertEqual(v - w, Box(a - d, b - c))
            self.assertEqual(v.absolute().lo, min(map(abs, range(a, b + 1))))
        with self.assertRaises(ValueError):
            Box(2, 1)

    def test_matrix_decisions(self):
        def decide(vals, v):
            return compare([0, 0, 0], [Box(Q(k), Q(k)) for k in vals], Box(Q(0), Q(1)), v)

        self.assertEqual(decide((1, 1, 1), Q(2))["test"], "open")
        self.assertEqual(decide((1, 2, 1), Q(2))["test"], "saddle")
        self.assertEqual(decide((1, 0, 1), Q(1))["test"], "passes")
        self.assertEqual(decide((-1, 0, -1), Q(2))["sign"], 1)
        self.assertEqual(decide((-1, 0, -1), Q(2))["test"], "clock")
        self.assertEqual(decide((1, 0, 9), Q(5, 3))["test"], "passes")
        self.assertEqual(decide((1, 0, 9), Q(5, 3) + Q("1e-40"))["test"], "clock")


class Vacuum(unittest.TestCase):
    def test_negative_control(self):
        a = vacuum.study(load("toy"))
        b = vacuum.study(load("wrong"))
        self.assertEqual(a["input"]["source"], b["input"]["source"])
        self.assertEqual(a["groups"][0]["test"], "stable")
        self.assertEqual(b["groups"][0]["test"], "saddle")
        self.assertIsNone(a["demand"])

    def test_phase_checks(self):
        low = Box(Q(-7), Q(-5))
        for n in range(1, 16):
            for g in schemes(n):
                z = vacuum.symmetry(g, low, Q(12))
                pts = set(g.nodes())
                self.assertEqual(
                    z["positive_fourier"], all(((x + Q(1, 2)) % 1, y) in pts for x, y in pts)
                )
                self.assertEqual(
                    z.get("independent_reflection", False),
                    all(((-x) % 1, y) in pts for x, y in pts),
                )
                self.assertEqual("octagon" in z, n == 8 and g.a == 8 and g.k in (3, 5))

    def test_octagon_threshold(self):
        g = Group(8, 1, 3)
        self.assertEqual(vacuum.symmetry(g, Box(Q(6, 5), Q(4)), None)["all_scales"], "open")
        self.assertEqual(vacuum.symmetry(g, Box(Q(3, 2), Q(4)), None)["all_scales"], "saddle")
        self.assertEqual(vacuum.symmetry(g, Box(Q(-4), Q(-3, 2)), None)["all_scales"], "saddle")

    def test_weak_slope(self):
        self.assertEqual(saved("weak")["coupling"], ["-7", "-5"])
        self.assertEqual(saved("last")["coupling"], ["5", "7"])
        self.assertEqual(Q(saved("weak")["demand"]) * Q(14, 25), Q(saved("full")["demand"]))

    def test_import(self):
        p = shield.replay(ROOT / "reports/shield/eight.json")
        self.assertEqual(vacuum.generate(p, load("scan")), saved("scan"))
        self.assertEqual(vacuum.observe(saved("scan"), load("wide")), saved("wide"))
        self.assertEqual(vacuum.observe(saved("scan"), load("small")), saved("small"))
        for v in ({"source": {}}, {"field": "bad", "limit": 1}, {"limit": 1}):
            with self.assertRaises(ValueError):
                vacuum.generate(p, v)

    def test_invalid(self):
        base = load("toy")
        for change in (
            {"budget": 0},
            {"budget": 7},
            {"frontier": False},
            {"budget": 10, "frontier": 3},
            {"field": "qcd"},
            {"limit": True},
            {"limit": 0},
            {"limit": 1},
            {"bad": 0},
            {"coupling": [-7, 5]},
            {"coupling": [1, 5]},
            {"coupling": [-5, -7]},
            {"coupling": [0, 0]},
            {"coupling": "55"},
            {"coupling": [1]},
        ):
            with self.assertRaises(ValueError):
                vacuum.study(base | change)
        for bad in ("one", "triple", "twin", "unequal", "fivecap"):
            with self.assertRaises(ValueError):
                vacuum.generate(
                    shield.replay(ROOT / f"reports/shield/{bad}.json"),
                    {"coupling": [5, 7], "limit": "1/100"},
                )
        with self.assertRaises(ValueError):
            vacuum.observe(saved("scan"), {"coupling": [5, 7]})

    def test_all_scales(self):
        self.assertEqual(saved("aligned")["groups"][0]["all_scales"], "clock")
        for k, s in (("skew", 1), ("reverse", -1)):
            t = saved(k)["groups"][0]
            self.assertEqual(t["octagon"], s)
            self.assertEqual(t["all_scales"], "saddle")
        z = saved("aligned")["input"]
        z["source"]["probe"]["fraction"] = "1/5"
        self.assertEqual(vacuum.study(z)["status"], "unresolved")


class Publication(unittest.TestCase):
    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/vacuum.json").read_text())
        r = flow["results"]
        for k in KEYS:
            self.assertEqual(r[k], saved(k))
        z = validate(r)
        self.assertEqual(z, saved("controls"))
        self.assertEqual(figure(z), (OUT / "stability.svg").read_text())
        self.assertEqual(z["audit"]["distinct_sums"], 642)

    def test_proofs(self):
        for k in PROOFS:
            code = vacuum_lean.certificate(saved(k))
            self.assertEqual(code, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", code)
            self.assertNotIn("sorry", code)
            self.assertIn("decide +kernel", code)

    def test_mutations(self):
        for field in ("test", "tail", "walks", "cells", "powers", "scheme", "positive_fourier"):
            z = saved("toy")
            z["groups"][0][field] = False
            with self.assertRaises(ValueError):
                vacuum.audit(z)
            with self.assertRaises(ValueError):
                vacuum_lean.certificate(z)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "toy.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            f = Path(d) / "case.json"
            p = Path(d) / "proof.lean"
            z = Path(d) / "child.json"
            self.assertEqual(
                vacuum.main([str(EX / "toy.toml"), "--json", str(f), "--emit", str(p)]), 0
            )
            self.assertEqual(json.loads(f.read_text()), saved("toy"))
            self.assertEqual(p.read_text(), (EX / "toy.lean").read_text())
            self.assertEqual(
                vacuum.main(
                    ["--resume", str(f), "--read", str(EX / "small.toml"), "--json", str(z)]
                ),
                0,
            )
            self.assertEqual(vacuum.main(["--replay", str(z)]), 0)
            self.assertEqual(vacuum.main(["--audit", str(z)]), 0)
