import contextlib
import io
import json
import math
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

from physics_cas import lab, pulses, pulses_check, pulses_lean, workflow
from physics_cas.rosen_plan import evaluate
from research import pulses_numerics as sim
from research.pulses_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def spectrum(*req, digits=8):
    return pulses.study({"mode": "spectrum", "conditions": list(req), "digits": digits})


class Spectra(unittest.TestCase):
    def test_every_power(self):
        for n, e in product(range(1, 25), (-1, 1)):
            r = spectrum([n, e], digits=24 if n == 24 else 4)
            pulses_check.verify(r)
            roots = r["search"][0]["traces"]
            expected = [
                2 * math.cos(j * math.pi / n) for j in reversed(range(1, n)) if (-1) ** j == e
            ]
            self.assertEqual(len(roots), len(expected))
            for (a, b), t in zip(roots, expected, strict=True):
                self.assertLessEqual(float(Q(a)), t + 2e-15)
                self.assertGreaterEqual(float(Q(b)), t - 2e-15)
                self.assertLessEqual(Q(b) - Q(a), Q(1, 10 ** r["input"]["digits"]))

    def test_simultaneous(self):
        # A rotation by j*pi/n satisfies the second test iff m*j is
        # divisible by n and the parity of the quotient matches f.
        for n, m, e, f in product(range(1, 8), range(1, 8), (-1, 1), (-1, 1)):
            r = spectrum([n, e], [m, f])
            valid = sum(
                1
                for j in range(1, n)
                if (-1) ** j == e and (m * j) % n == 0 and (-1) ** (m * j // n) == f
            )
            self.assertEqual(r["count"], valid, (n, m, e, f))
            pulses_check.verify(r)

    def test_redundant(self):
        r = spectrum(*([[5, -1], [10, 1]] * 4))
        self.assertEqual(r["count"], 2)
        self.assertEqual(r["search"][0]["common"], ["-1", "-1", "1"])
        pulses_check.verify(r)
        self.assertIn("criterion", pulses_lean.certificate(r))

    def test_matrices(self):
        for a, b, c in product((-1, 1, 3), repeat=3):
            d = Q(1 + b * c, a)
            M = a, b, c, d
            t = a + d
            w = (1, 0, 0, 1)
            for k, (u, v) in enumerate(pulses.powers(24)):
                x, y = (evaluate(list(map(Q, pulses.row(p))), t) for p in (u, v))
                self.assertEqual(w, (x * a + y, x * b, x * c, x * d + y), (M, k))
                w = sim.mul(w, M)

    def test_plan(self):
        r = saved("returns")
        self.assertEqual(r["first"], 6)
        self.assertEqual(pulses.observe(r, load("short")), saved("short"))
        self.assertIsNone(saved("short")["first"])
        self.assertEqual(pulses.observe(r, {"first": 4})["first"], 6)
        self.assertEqual(pulses.study({"mode": "plan", "first": 16, "target": 1})["first"], 16)
        self.assertEqual(pulses.study({"mode": "plan", "target": 1})["first"], 3)
        self.assertEqual(pulses.study({"mode": "plan", "target": -1})["first"], 2)
        self.assertEqual(pulses.observe(saved("irrational"), load("refined")), saved("refined"))
        self.assertEqual(pulses.observe(saved("irrational"), load("conflict")), saved("conflict"))
        self.assertEqual(pulses.observe(saved("mixed"), load("single")), saved("single"))

    def test_failures(self):
        for x in (
            [],
            [[1, True]],
            [[True, 1]],
            [[0, 1]],
            [[1, -2]],
            [[2, 0]],
            [[1]],
            [[1, 1, 1]],
            [[1, 1]] * 9,
            [[25, 1]],
        ):
            with self.subTest(req=x), self.assertRaises(ValueError):
                spectrum(*x)
        for v in [
            [],
            {},
            {"mode": "unknown"},
            {"mode": "waves", "digits": 2},
            {"mode": "spectrum", "target": 1},
            {"mode": "plan"},
            {"mode": "plan", "target": False},
            {"mode": "plan", "target": 1, "first": 6, "last": 5},
            {"mode": "plan", "target": 1, "digits": 25},
            {"mode": "plan", "target": -1, "first": 0},
        ]:
            with self.subTest(data=v), self.assertRaises(ValueError):
                pulses.study(v)
        for v in (None, {}, {"mode": "waves"}, {"last": 0}, {"digits": False}):
            with self.assertRaises(ValueError):
                pulses.observe(saved("returns"), v)


class Optics(unittest.TestCase):
    def test_oscillator(self):
        # A constant profile is an independent analytic test for the coupled update.
        for z in (-1, 0, 1):
            with patch.object(sim, "grid", lambda n: [1.0] * (2 * n + 1)):
                a, b, c, d = sim.matrix(128, z)
                x, v, clock = sim.propagate(128, z, 0.75, -0.125, [])
            co, si = {0: (1, 1), 1: (math.cos(1), math.sin(1)), -1: (math.cosh(1), math.sinh(1))}[z]
            for q, r in zip((a, b, c, d), (co, si, -z * si, co), strict=True):
                self.assertAlmostEqual(q, r, places=9)
            self.assertAlmostEqual(clock, x * v + 0.75 * 0.125, places=8)

    def test_flat(self):
        for i in range(-8, 41):
            x = i / 32
            self.assertTrue(0 <= sim.bump(x) <= 1)
            self.assertEqual(sim.bump(x), sim.bump(1 - x))
            if x <= 0 or 1 <= x:
                self.assertEqual(sim.bump(x), 0)
            if 0.25 <= x <= 0.75:
                self.assertEqual(sim.bump(x), 1)
        path, d = sim.ray(64, 1, 0, 1, 2)
        self.assertEqual(path[-1], (9, 2))
        self.assertEqual(d, 16)

    def test_scattering(self):
        for r in (-1, -0.375, 0, 0.25, 1):
            z = sim.tune(128, r)
            self.assertGreater(z, math.pi**2 / 16)
            self.assertLessEqual(z, 48)
            self.assertLess(sim.residual(256, r, z), 1e-6)
        a, b = saved("controls")["shooting"]["rows"][::4]
        self.assertEqual(a["ricci_at_center"], "0.000000000")
        self.assertGreater(float(b["ricci_at_center"]), math.pi**2 / 8)

    def test_symplectic(self):
        for z in (-3.5, 1.25):
            a, b, c, d = sim.matrix(512, z)
            self.assertAlmostEqual(a * d - b * c, 1, places=11)
            self.assertAlmostEqual(a, d, places=11)


class Replay(unittest.TestCase):
    def test_check_corrupt(self):
        for k, path, val in [
            ("returns", ["first"], 1),
            ("returns", ["search", 0, "conditions", 0, 0], 4),
            ("returns", ["search", 1, "traces"], [["0", "0"]]),
            ("irrational", ["search", 0, "common", 0], "0"),
            ("irrational", ["search", 0, "equations", 0, 2], "17"),
            ("irrational", ["search", 0, "combination", 0, 0], "102"),
            ("irrational", ["search", 0, "factors", 1, 0], "24"),
            ("irrational", ["search", 0, "traces", 0, 0], "-1"),
            ("irrational", ["search", 0, "traces", 1], ["1", "1"]),
            ("irrational", ["count"], 0),
            ("demo", ["wave", "cells"], 5),
            ("demo", ["wave", "delta_v"], "0"),
            ("demo", ["wave", "closed_error_Ruu_for_extremes"], "1"),
            ("mixed", ["status"], "excluded"),
            ("short", ["trace_domain"], ["-3", "2"]),
        ]:
            r = saved(k)
            br = r
            for j in path[:-1]:
                br = br[j]
            self.assertNotEqual(br[path[-1]], val)
            br[path[-1]] = val
            for test in (pulses_check.verify, pulses_lean.certificate):
                with self.subTest(k=k, path=path, test=test), self.assertRaises(ValueError):
                    test(r)
        for key in (
            "format",
            "input",
            "trace_domain",
            "wave",
            "count",
            "first",
            "status",
            "search",
        ):
            r = saved("demo")
            r[key] = None
            with self.assertRaises(ValueError):
                pulses.audit(r)

    def test_files(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/pulses.json").read_text())
        ElementTree.parse(OUT / "beams.svg")
        for k in inputs():
            r = saved(k)
            self.assertEqual(flow["results"][k], r)
            p = pulses_lean.certificate(r)
            self.assertEqual(p, (EX / (k + ".lean")).read_text())
            self.assertNotIn("sorry", p)
            self.assertEqual(p.count("theorem realization"), len(r["search"]))
            self.assertEqual(p.count("theorem criterion"), len(r["search"]))
            self.assertIn("#print axioms Brinkmann.extremes", p)
            self.assertIn("#print axioms Pulse.limited", p)
            self.assertIn("M.det=1 → -2<M.tr → M.tr<2", p)
            self.assertEqual("∃ z ∈ Ioc critical 48" in p, k == "demo")

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as log:
            path = Path(tmp) / "plan.json"
            out = Path(tmp) / "plan.lean"
            self.assertEqual(pulses.main([str(EX / "returns.toml"), "--json", str(path)]), 0)
            self.assertEqual(pulses.main(["--replay", str(path), "--emit", str(out)]), 0)
            self.assertEqual(pulses.main(["--audit", str(path)]), 0)
            self.assertEqual(
                pulses.main(["--resume", str(path), "--read", str(EX / "short.toml")]), 0
            )
            self.assertIn("theorem constraints", out.read_text())
            self.assertIn("CERTIFICATES_CHECKED", log.getvalue())
            self.assertIn("в заданном диапазоне нет", log.getvalue())
