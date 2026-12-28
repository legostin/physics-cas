import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import commands, lab, saddle, saddle_lean, workflow
from physics_cas.evolve_model import Box, compile_model, point
from physics_cas.saddle_modes import (
    chart,
    enumerate_modes,
    inertia,
    instability,
    symmetry,
)
from research.saddle_checks import KEYS, validate
from research.saddle_figure import figure
from research.saddle_inputs import EX, FLOW, OUT, ROOT, load


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def setup(items):
    src = {"finite": {"budget": 1, "radius_sq": 3, "modes": items}}
    z = compile_model(src)
    return z, enumerate_modes(src, z)


class HalfPeriods(unittest.TestCase):
    def test_reflected_matrix(self):
        modes = [[3, -2, 1], [-1, 0, 4], [1, 0, 5], [0, 1, 1]]
        m, s = setup(modes)
        self.assertEqual(len(s.weights), 4)
        for i, j in product(range(2), repeat=2):
            sh = chart(m, s, (i, j))
            a, b, c = sh.matrix
            x, y = (-1) ** i, (-1) ** j
            self.assertEqual(a.lo, a.hi)
            self.assertEqual((a.lo, b.lo, c.lo), (18 * x, -6 * y, 4 * x + y))
            self.assertEqual(sh.height.lo, 12 * (10 * i + j))
            self.assertEqual(sh.orientation, x * y)

    def test_even_cost_can_hide_barrier(self):
        m, s = setup([[2, 0, 1], [0, 2, 1]])
        t = chart(m, s, (1, 0))
        self.assertEqual(t.height.hi, 0)
        self.assertEqual(t.path, 12)
        self.assertEqual(symmetry(s, t), "exact")

    def test_same_height_does_not_imply_same_orbit(self):
        m, s = setup([[1, 2, 1], [1, -2, 2]])
        t = chart(m, s, (0, 1))
        self.assertEqual(t.height.hi, 0)
        self.assertEqual(symmetry(s, t), "broken")

    def test_joined_reflection_orbit(self):
        m, s = setup([[1, 2, 1], [-1, -2, 2], [1, -2, 3]])
        self.assertEqual(symmetry(s, chart(m, s, (0, 1))), "exact")
        self.assertEqual(symmetry(s, chart(m, s, (1, 0))), "broken")

    def test_sub_grid_odd_mode(self):
        m, s = setup([[2, 0, 1], [0, 2, 1], [1, 0, "1/" + str(10**65)]])
        t = chart(m, s, (1, 0))
        self.assertEqual(t.height.lo, 0)
        self.assertEqual(symmetry(s, t), "broken")

    def test_shift_of_both_fields(self):
        m, s = setup([[1, -1, 1], [1, 1, 2]])
        t = chart(m, s, (1, 1))
        self.assertEqual(t.matrix, m.matrix)
        self.assertEqual(t.orientation, 1)
        self.assertEqual(symmetry(s, t), "exact")

    def test_saddle_rate(self):
        p = tuple(point(Q(z)) for z in (-4, 0, 1))
        self.assertEqual(inertia(p), "saddle")
        self.assertEqual(instability(p), ["1/2", "1/2"])
        self.assertEqual(inertia((Box(-1, 1), p[1], p[2])), "open")
        self.assertEqual(inertia((p[0], p[1], p[0])), "maximum")
        self.assertIsNone(instability((p[2], p[1], p[2])))

    def test_nonintegral_or_signed(self):
        for v in (["1/2", 0, 1], [0, 2, "-1/100"]):
            with self.assertRaises(ValueError):
                setup([[1, 0, 1], [0, 1, 1], v])


class Families(unittest.TestCase):
    def test_exact_control(self):
        r = saddle.study(load("exact"))
        self.assertEqual(r["status"], "ambiguous")
        w = r["witness"]
        self.assertEqual((w["charts"], w["signs"]), (["s00", "s01"], [1, -1]))
        self.assertTrue(w["connected"] and w["same_clock"])
        self.assertEqual(Q(w["difference"]), 0)

    def test_shifted_control(self):
        z = saddle.study(load("broken"))
        t = z["trials"]["s01"]
        self.assertEqual(t["inertia"], "saddle")
        self.assertEqual(Q(t["height"][0]), Q(1, 25))
        self.assertFalse(z["witness"]["same_clock"])
        self.assertTrue(z["witness"]["connected"])

    def test_barrier_not_a_global_result(self):
        z = saved("detached")
        self.assertTrue(z["witness"]["same_clock"])
        self.assertFalse(z["witness"]["connected"])
        self.assertEqual(z["trials"]["s01"]["status"], "center_above")
        self.assertEqual(saved("blocked")["status"], "unresolved")

    def test_minimum_at_interior(self):
        d = load("exact")
        d["source"]["source"]["initial"]["q"] = [0, 0]
        d["source"]["line"] = {"q": [5, 0]}
        d["source"]["range"] = [-1, 1]
        z = saddle.study(d)["trials"]["s00"]
        self.assertEqual(z["minimum_at"], "1/2")
        self.assertLess(Q(z["energy_lower"]), 2)
        self.assertLess(2, Q(z["energy_upper"]))
        self.assertEqual(z["status"], "unresolved")

    def test_tight_majorant_fails_open(self):
        z = saved("narrow")
        self.assertEqual(z["status"], "unresolved")
        self.assertEqual(z["trials"]["s01"]["guard"]["status"], "open")
        self.assertNotIn("witness", z)
        self.assertEqual(saved("highMinus")["status"], "ambiguous")

    def test_constant_energy_cannot_be_dropped(self):
        lo, hi = (saved(k)["trials"]["s01"] for k in ("lower", "upper"))
        E = Q(saved("lower")["common"]["potential"]["budget"][1])
        self.assertLess(Q(lo["guard"]["energy"]["range"][1]), E)
        self.assertGreater(Q(lo["energy_lower"]), E)
        self.assertEqual(lo["status"], "over_budget")
        self.assertEqual(hi["status"], "covered")
        self.assertLess(Q(hi["energy_upper"]), E)

    def test_sign_ambiguity(self):
        for k, trial, sgn in (("highMinus", "s01", -1), ("highPlus", "s10", 1)):
            z = saved(k)
            self.assertEqual(z["pairs"], 4)
            w = z["witness"]
            self.assertEqual(w["charts"], ["s00", trial])
            self.assertEqual(w["signs"], [sgn, -sgn])
            self.assertGreater(Q(w["plan"]["strongest"][0]["minimum"]), Q(".01418"))
            self.assertTrue(0 < Q(w["difference"]) < Q(".000847"))
            for key in w["charts"]:
                t = z["trials"][key]
                self.assertGreater(Q(t["guard"]["total_error"]), Q(t["guard"]["motion_error"]))
                self.assertTrue(t["connected"])
                self.assertTrue(t["within"])

    def test_relative_time(self):
        s = load("exact")
        a = saddle.study(s)["witness"]
        s["source"]["source"]["initial"]["reference"] = 98765
        self.assertEqual(a, saddle.study(s)["witness"])

    def test_out_of_bounds(self):
        for k, v in (
            ("exposure", "unknown"),
            ("padding", -1),
            ("D", 0),
            ("response", 0),
            ("typo", 1),
        ):
            with self.assertRaises(ValueError):
                saddle.study(load("exact") | {k: v})
        d = load("exact")
        d["data"]["contrasts"][0][0] = -5
        with self.assertRaises(ValueError):
            saddle.study(d)

    def test_bad_anchor(self):
        s = load("exact")
        s["data"]["contrasts"][1][2] = 10000
        z = saddle.study(s)
        self.assertEqual(z["status"], "unresolved")
        self.assertFalse(z["trials"]["s00"]["clock"]["passed"])

    def test_paired_mean_weaker(self):
        a, b = (saved(k)["witness"] for k in ("centers", "highMinus"))
        self.assertEqual(a["charts"], b["charts"])
        self.assertLess(
            Q(a["plan"]["strongest"][0]["minimum"]), Q(b["plan"]["strongest"][0]["minimum"])
        )

    def test_prohibit_overrides(self):
        z = saved("highMinus")
        for field in ("D", "response"):
            with self.assertRaises(ValueError):
                saddle.study(z["input"] | {field: 1})
        with self.assertRaises(ValueError):
            saddle.generate(z, {})

    def test_one_and_both_refuted(self):
        for k, status in (
            ("loose", "unresolved"),
            ("tight", "both_excluded"),
            ("signed", "pruned"),
        ):
            z = saved(k)
            self.assertEqual(z["status"], status)
        r = saved("signed")
        self.assertEqual([k for k, q in r["opening"].items() if q["excluded"]], ["s00"])

    def test_cannot_reopen(self):
        with self.assertRaises(ValueError):
            saddle.observe(saved("signed"), load("tight"))
        with self.assertRaises(ValueError):
            saddle.observe(saved("blocked"), load("tight"))

    def test_exposed_corner(self):
        a = saved("exact")
        # A point on the boundary of the force band must not be excluded.
        x = Q(a["witness"]["plan"]["strongest"][0]["minimum"])
        q = saddle.observe(a, {"readings": [[0, 0, 0], [1, str(x), str(x)], [2, 0, 0]]})
        self.assertFalse(q["opening"]["s00"]["excluded"])
        self.assertTrue(q["opening"]["s01"]["excluded"])


class Publication(unittest.TestCase):
    def test_audit(self):
        for k, field in (
            ("broken", "height"),
            ("highMinus", "center_path"),
            ("exact", "symmetry"),
            ("narrow", "guard"),
            ("lower", "energy_lower"),
        ):
            z = saved(k)
            z["trials"]["s01"][field] = None
            with self.assertRaises(ValueError):
                saddle_lean.certificate(z)
        z = saved("highPlus")
        z["witness"]["signs"].reverse()
        with self.assertRaises(ValueError):
            saddle.audit(z)

    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/saddle.json").read_text())
        z = validate(flow["results"])
        for k in KEYS:
            self.assertEqual(flow["results"][k], saved(k))
        self.assertEqual(saved("controls"), z)
        self.assertEqual(figure(z), (OUT / "ambiguity.svg").read_text())

    def test_proofs(self):
        for k in KEYS:
            p = saddle_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "exact.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            p = Path(d) / "out.json"
            e = Path(d) / "out.lean"
            self.assertEqual(
                saddle.main([str(EX / "exact.toml"), "--json", str(p), "--emit", str(e)]), 0
            )
            self.assertIn("по симметрии", stream.getvalue())
            self.assertEqual(e.read_text(), (EX / "exact.lean").read_text())
            self.assertEqual(saddle.main(["--audit", str(p)]), 0)
            self.assertEqual(saddle.main(["--resume", str(p), "--read", str(EX / "tight.toml")]), 0)
