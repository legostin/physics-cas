import contextlib
import io
import json
import math
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

from physics_cas import beams, beams_check, beams_lean, lab, workflow
from research import beams_numerics as sim
from research.beams_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def windows(w, n):
    r = beams.study({"mode": "schedule", "windows": w, "extra": n})
    beams_check.verify(r)
    return r


def design(e, n):
    r = beams.study({"mode": "design", "epsilon": e, "rate": n})
    beams_check.verify(r)
    return r


def optimum(lengths, n):
    if not lengths:
        return Q(0)
    return min(
        max(l / (1 + ix.count(i)) for i, l in enumerate(lengths))
        for ix in combinations_with_replacement(range(len(lengths)), n)
    )


class Sampling(unittest.TestCase):
    def test_exhaustive(self):
        # Compare all count allocations. Positions are unconstrained reals.
        pairs = [list(x) for x in combinations_with_replacement(range(5), 2)]
        for w in combinations_with_replacement(pairs, 3):
            for n in range(5):
                r = windows(list(reversed(w)), n)
                lengths = [Q(b) - Q(a) for a, b in r["missed"]]
                self.assertEqual(Q(r["max_gap"]), optimum(lengths, n))

    def test_points(self):
        self.assertEqual(windows([], 0)["witness"], ["0", "4"])
        self.assertEqual(windows([], 2)["selected"], ["4/3", "8/3"])
        self.assertEqual(windows([[0, 0], [4, 4], [1, 1], [1, 1]], 1)["selected"], ["5/2"])
        self.assertEqual(windows([[3, 4], [0, 1], [1, 3]], 32)["max_gap"], "0")
        self.assertEqual(
            windows([["1/4", "2/4"], ["3/8", "5/8"]], 0)["missed"], [["0", "1/4"], ["5/8", "4"]]
        )

    def test_full_size(self):
        r = windows([[f"{j}/5", f"{j}/5"] for j in range(1, 17)], 32)
        self.assertEqual(len(r["selected"]), 32)
        self.assertEqual(len(r["packing"]), 33)
        lean = beams_lean.certificate(r)
        self.assertEqual(lean.count("Pack.slot"), 33)
        self.assertIn("∀ G : Finset ℝ, G.card≤32", lean)

    def test_border(self):
        for n in (4, 8, 33, 34, "343/10", "69/2", 35, 36, "36001/1000", 37):
            for e in (1, "1/2", "1/3", "1/4", "1/1234567890123456789012345678901234567890"):
                r = design(e, n)
                v = 34 + 2 * Q(e) ** 2
                self.assertEqual(r["status"] == "certified", v < Q(n))
                self.assertEqual(r["first_integer"], int(v) + 1)
                if r["tuning"] is not None:
                    d = Q(r["tuning"][1])
                    self.assertEqual((Q(n) - 2) * d, 2)
                    self.assertLess((16 + Q(e) ** 2) * d, 1)
        self.assertEqual(design(1, 36)["tuning"], None)

    def test_bad(self):
        for q in (
            [],
            {},
            {"mode": "other"},
            {"mode": "design"},
            {"mode": "schedule", "epsilon": 1},
        ):
            with self.assertRaises(ValueError):
                beams.study(q)
        for w in (
            None,
            3,
            {},
            [[]],
            [[0, 1, 2]],
            [[0, True]],
            [[1, 0]],
            [[0, 5]],
            [[-1, 2]],
            [[0, 1]] * 17,
            [[0, "4/0"]],
        ):
            with self.assertRaises(ValueError):
                windows(w, 0)
        for x in (True, 0.5, -1, 33, "2"):
            with self.assertRaises(ValueError):
                windows([], x)
        for e, n in ((0, 4), (2, 4), (1, "399/100"), (True, 37), (1, False), (1, None), (0.5, 37)):
            with self.assertRaises(ValueError):
                design(e, n)
        for patch0 in (None, {}, [], {"mode": "schedule"}, {"rate": 35}):
            with self.assertRaises(ValueError):
                beams.observe(beams.study(load("demo")), patch0)


class Integration(unittest.TestCase):
    def test_smooth(self):
        for i in range(-8, 41):
            t = i / 32
            h = sim.bump(t)
            f = sim.tilt(t)
            self.assertEqual(h[0], sim.bump(1 - t)[0])
            self.assertEqual(f[0], -sim.tilt(1 - t)[0])
            if not 0 < t < 1:
                self.assertEqual(f, (0, 0, 0))
            if 0.25 <= t <= 0.75:
                self.assertEqual(f, (t - 0.5, 1, 0))
        s = 1e-6
        for t in (0.071, 0.16, 0.229, 0.419, 0.809, 0.921):
            for j in (0, 1):
                finite = (sim.tilt(t + s)[j] - sim.tilt(t - s)[j]) / (2 * s)
                self.assertAlmostEqual(finite, sim.tilt(t)[j + 1], delta=3e-6)

    def test_source(self):
        (f, g, k, m) = sim.grid(512)
        self.assertAlmostEqual(m, 0.75)
        self.assertEqual(g[0], 0.0)
        self.assertAlmostEqual(g[-1], 0.75)
        self.assertTrue(all(d == 1 for (_, d, _), z in zip(f, k, strict=True) if z != 0))
        self.assertLessEqual(max(map(abs, k)), 16)
        for i in range(8, 1017, 8):
            d2 = 1024**2 * (g[i + 1] - 2 * g[i] + g[i - 1])
            self.assertAlmostEqual(d2, k[i], delta=0.04)

    def test_zero_and_constant(self):
        for n in (8, 37):
            z = sim.integrate(64, n, 0, 0, True)
            for mat in z["matrices"]:
                for a, b in zip(mat, (1, 4, 0, 1), strict=True):
                    self.assertAlmostEqual(a, b, places=11)
            self.assertAlmostEqual(z["clock"], 0, places=11)

        # Two consecutive equal subintervals in optical time, no middle drift.
        def uniform(steps, n, e, a):
            return [[(0.0, 1.0, -1.0, 1.0)] * (2 * steps + 1)] * 2

        with patch.object(sim, "profile", uniform):
            z = sim.integrate(128, 2, 1, 0)
        for i, sign in enumerate((1, -1, 1)):
            c, s = (math.cos(1), math.sin(1)) if sign == 1 else (math.cosh(1), math.sinh(1))
            for x, y in zip(z["matrices"][i], (c, 4 * s, -sign * s / 4, c), strict=True):
                self.assertAlmostEqual(x, y, places=10)
        self.assertLess(z["clock"], 2e-10)

    def test_convergence(self):
        for n, e in product([8, 37], [1.0, 1 / 16, 1 / 4096]):
            a = sim.compare(n, e, 256)
            b = sim.compare(n, e, 512)
            self.assertAlmostEqual(a["a"], b["a"], places=10)
            self.assertGreater(b["minimum"], 0)
            self.assertLess(b["matrices"][2][2], 0)
            self.assertLess(b["mismatch"], max(1e-11, a["mismatch"] / 10))

    def test_diagonal(self):
        n, e = 37, 1 / 16
        a = sim.tune(512, n, e)[0]
        path = sim.integrate(512, n, e, a, True)["path"]
        self.assertGreater(max(abs(x - y) for _, x, y, *_ in path), 0.035)
        for j in (0, 512, 513, -1):
            self.assertAlmostEqual(path[j][1], path[j][2], places=7)
        self.assertAlmostEqual(path[-1][1], path[-1][3], places=7)


class Replay(unittest.TestCase):
    def test_corrupt(self):
        for k, field, new in [
            ("demo", "selected", []),
            ("demo", "packing", [["1/4", "5/8"]] * 6),
            ("demo", "packing", []),
            ("demo", "subdivisions", [2, 4, 3]),
            ("demo", "chain", []),
            ("demo", "witness", ["0", "3/8"]),
            ("demo", "max_gap", "1/4"),
            ("demo", "missed", []),
            ("contact", "max_gap", "1"),
            ("covered", "witness", ["0", "0"]),
            ("empty", "status", "covered"),
            ("edge", "tuning", ["0", "1/16"]),
            ("weak", "rate", "37"),
            ("fractional", "first_integer", 36),
            ("design", "epsilon", "1/2"),
            ("design", "edge", "37"),
            ("design", "budget_upper_open", "1/18"),
            ("design", "budget_lower_closed", "1/17"),
            ("smaller", "status", "certified"),
        ]:
            r = saved(k)
            self.assertNotEqual(r[field], new)
            r[field] = new
            for test in (beams_check.verify, beams.audit, beams_lean.certificate):
                with self.subTest(k=k, field=field, test=test), self.assertRaises(ValueError):
                    test(r)
        for k in ("demo", "design"):
            for item in saved(k):
                r = saved(k)
                del r[item]
                with self.assertRaises(ValueError):
                    beams.audit(r)

    def test_records(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/beams.json").read_text())
        ElementTree.parse(OUT / "coverage.svg")
        for k in inputs():
            r = saved(k)
            self.assertEqual(r, flow["results"][k])
            p = beams_lean.certificate(r)
            self.assertEqual(p, (EX / (k + ".lean")).read_text())
            self.assertNotIn("sorry", p)
            for name in ("weak", "coverage", "diagonal", "Gap.hide"):
                self.assertIn("#print axioms Beam." + name, p)
            self.assertEqual("Beam.family ((interval" in p, r["status"] == "certified")
            self.assertEqual("Barrier observed" in p, r["status"] == "blind")
            self.assertEqual("¬Ambiguous" in p, r["status"] == "covered")

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as log:
            path = Path(tmp) / "plan.json"
            out = Path(tmp) / "plan.lean"
            self.assertEqual(beams.main([str(EX / "empty.toml"), "--json", str(path)]), 0)
            self.assertEqual(beams.main(["--audit", str(path)]), 0)
            self.assertEqual(beams.main(["--replay", str(path), "--emit", str(out)]), 0)
            self.assertEqual(
                beams.main(["--resume", str(path), "--read", str(EX / "thirds.toml")]), 0
            )
            self.assertEqual(beams.main([str(EX / "contact.toml")]), 0)
            self.assertEqual(beams.main([str(EX / "design.toml")]), 0)
            self.assertEqual(beams.main([str(EX / "edge.toml")]), 0)
            self.assertIn("CERTIFICATES_CHECKED", log.getvalue())
            self.assertIn("4/3", log.getvalue())
            self.assertIn("theorem constraints", out.read_text())
