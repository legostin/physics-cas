import contextlib
import io
import json
import math
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import lab, rosen, rosen_check, rosen_lean, workflow
from physics_cas.rosen_plan import evaluate, gap, halves
from physics_cas.scale_laws import bernstein
from research.rosen_inputs import EX, FLOW, OUT, ROOT, inputs, load
from research.rosen_source import coordinates, integrate


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


class Slab(unittest.TestCase):
    def test_threshold(self):
        for k in range(1, 13):
            a = Q(1, 12)
            r = rosen.study({"mode": "slab", "degree": k, "amplitude": str(a)})
            rosen_check.verify(r)
            m = r["model"]
            x = Q(2 * k - 1, 2 * k)
            self.assertEqual(Q(m["maximum"]), 4 * k * k * a * a * x ** (2 * k - 1) * (1 - x))
            self.assertEqual(Q(m["argmax"]), x)
            self.assertTrue(all(Q(c) > 0 for c in m["factor"]))
            mu = k * a * a * Q(math.comb(4 * k - 2, 2 * k - 1), 4 ** (2 * k - 1))
            self.assertEqual(Q(m["mean"]), mu)

    def test_equality(self):
        m = saved("edge")
        self.assertEqual(m["model"]["count"], 2)
        self.assertEqual(m["model"]["factor"], ["1"])
        self.assertEqual(m["signals"][-1]["minimum"], "0")
        self.assertTrue(m["model"]["at_zero"])
        self.assertEqual(saved("one")["status"], "unique")
        self.assertEqual(saved("empty")["model"]["count"], 0)
        self.assertEqual(saved("many")["model"]["count"], 4)

    def test_large_threshold(self):
        n = 10**30
        z = rosen.study({"mode": "slab", "degree": 1, "amplitude": f"1/{n}"})
        self.assertEqual(z["model"]["count"], n)
        self.assertTrue(z["model"]["at_zero"])
        self.assertIsNone(z["sensor"])
        rosen_check.verify(z)

    def test_first_impossible(self):
        r = rosen.study(load("demo"))
        self.assertEqual(r, saved("demo"))
        self.assertEqual(r["model"]["first_impossible"], "-11/16")
        self.assertEqual(r["model"]["mean"], "5/128")
        self.assertEqual([v["mean"] for v in r["signals"]], ["123/128", "27/32", "83/128"])
        self.assertEqual(r["sensor"]["crossing"]["bracket"], ["1/8", "3/16"])
        x = Q(r["sensor"]["x"])
        frac = math.asin(math.sqrt(x)) / math.pi
        self.assertAlmostEqual(frac, 0.13430975, places=7)
        self.assertLess(2 * Q("3/20"), Q(r["sensor"]["lower"]))
        self.assertLess(Q(r["sensor"]["upper"]), 2 * Q("19/125"))
        self.assertEqual(rosen.observe(r, load("noisy")), saved("noisy"))
        self.assertEqual(saved("noisy")["sensor"]["status"], "overlap")

    def test_physical_rays(self):
        for k, orders in [(1, [1, 6, 12]), (3, [2, 4]), (6, [1, 2])]:
            r = rosen.study(
                {"mode": "slab", "degree": k, "amplitude": "1/20", "orders": orders, "budget": 1}
            )
            rosen_check.verify(r)
            for n, row in zip(orders, r["curves"], strict=True):
                for j in range(25):
                    x = Q(j, 24)
                    t = math.asin(math.sqrt(x)) * n
                    d = (n * k / 10) * math.sin(t) ** (2 * k - 1) * math.cos(t)
                    self.assertAlmostEqual(
                        float(evaluate(list(map(Q, row)), x)), 1 - d * d, places=12
                    )

    def test_reject_slab(self):
        for patch in [
            {"degree": False},
            {"degree": 13},
            {"orders": [1, 4]},
            {"orders": [1, 1]},
            {"orders": None},
            {"orders": [2, 1]},
            {"orders": [1]},
            {"amplitude": "0"},
            {"amplitude": "-1"},
            {"amplitude": 0.2},
            {"amplitude": "1/0"},
            {"amplitude": True},
            {"degree": 7, "amplitude": "1/20", "orders": [1, 2]},
            {"mode": "other"},
            {"extra": 0},
        ]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                rosen.study(load("demo") | patch)
        with self.assertRaises(ValueError):
            rosen.study(load("one") | {"budget": 12})


class Sensors(unittest.TestCase):
    def test_zero(self):
        for curves in [[[0], [0]], [[0, 1], [0], [0], [1]]]:
            r = rosen.study({"mode": "sensor", "curves": curves})
            self.assertEqual(r["status"], "overlap")
            self.assertEqual(r["sensor"]["upper"], "0")
            self.assertIn("theorem impossible", rosen_lean.certificate(r))
        self.assertEqual(saved("duplicate")["sensor"]["upper"], "0")

    def test_touching(self):
        for rows in permutations(([0], [0, 1], [1])):
            r = rosen.study({"mode": "sensor", "curves": list(rows), "error": "1/4"})
            self.assertEqual(r["status"], "overlap")
            self.assertEqual(r["sensor"]["upper"], "1/2")
            self.assertEqual(r["sensor"]["x"], "1/2")
            self.assertIn("theorem best", rosen_lean.certificate(r))
            self.assertEqual(rosen.observe(r, {"error": "249/1000"})["status"], "separated")

    def test_budget(self):
        r = saved("stopped")
        self.assertEqual(r["status"], "unresolved")
        self.assertFalse(r["sensor"]["precision_met"])
        self.assertEqual(rosen.observe(r, {"budget": 8}), saved("finished"))
        self.assertEqual(saved("finished")["sensor"]["upper"], "1/4")
        self.assertEqual(saved("restricted")["sensor"]["upper"], "1/4")

    def test_subdivision(self):
        for row in [[0], [-1, 1], [0, 0, -2, 3], [-3, 0, 1, 0, -2, 5]]:
            row = list(map(Q, row))
            a, b = Q(1, 9), Q(4, 5)
            t = (a + b) / 2
            self.assertEqual(
                halves(bernstein(row, a, b)), (bernstein(row, a, t), bernstein(row, t, b))
            )

    def test_cover(self):
        # Different closest pairs on opposite sides. No single pair suffices.
        s = saved("cross")["sensor"]
        self.assertEqual(len({tuple(w["pair"]) for w in s["cover"]}), 2)
        for k in ("cross", "demo", "edge", "noisy", "stopped"):
            data = saved(k)
            rows = [tuple(map(Q, r)) for r in data["curves"]]
            ss = data["sensor"]
            self.assertEqual(Q(ss["lower"]), gap(rows, Q(ss["x"])))
            for j in range(81):
                self.assertLessEqual(gap(rows, Q(j, 80)), Q(ss["upper"]))

    def test_unordered(self):
        rows = [[2, -1, 2], [-2, 1, 4], [0, 0, 2], [0, 1], [3, 1, -6], [2, 3, -9], [1], [0]]
        r = rosen.study({"mode": "sensor", "curves": rows, "range": ["1/14", "13/14"]})
        rosen_check.verify(r)
        s = r["sensor"]
        self.assertTrue(s["precision_met"])
        self.assertGreater(Q(s["lower"]), 0)
        vals = list(map(Q, s["values"]))
        self.assertEqual(min(abs(a - b) for a, b in combinations(vals, 2)), Q(s["lower"]))

    def test_reject(self):
        for patch in [
            {"range": [1, 0]},
            {"range": [0, "3/2"]},
            {"range": [0, 0]},
            {"error": -1},
            {"precision": 0},
            {"budget": True},
            {"budget": 129},
            {"curves": [[1]]},
            {"curves": [[1]] * 9},
            {"curves": [[0], []]},
            {"curves": [[0], [1] * 26]},
            {"curves": [[0], [1, 0]]},
            {"curves": [["(x)"], [1]]},
            {"curves": [[True], [2]]},
        ]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                rosen.study(load("cross") | patch)


class Replay(unittest.TestCase):
    def test_mutated(self):
        for path, val in [
            (["model", "count"], 4),
            (["model", "primitive", 1], "1"),
            (["model", "factor", 0], "0"),
            (["model", "mean"], "1"),
            (["signals", 1, "mean"], "1"),
            (["curves", 2, 1], "1"),
            (["sensor", "values", 1], "0"),
            (["sensor", "lower"], "0"),
            (["sensor", "range", 0], "1/4"),
            (["sensor", "cover", 0, "slab", 1], "1/2"),
            (["sensor", "cover", 0, "controls", 1], "42"),
            (["sensor", "crossing", "cap"], "0"),
            (["sensor", "crossing", "derivatives", 1, 0], "1"),
            (["sensor", "crossing", "crossing", 1], "42"),
            (["sensor", "error"], "1"),
            (["sensor", "status"], "overlap"),
            (["sensor", "precision_met"], False),
            (["status"], "empty"),
            (["input", "orders"], [1, 2]),
        ]:
            m = saved("demo")
            branch = m
            for step in path[:-1]:
                branch = branch[step]
            self.assertNotEqual(branch[path[-1]], val)
            branch[path[-1]] = val
            with self.subTest(path=path), self.assertRaises(ValueError):
                rosen_check.verify(m)
            with self.assertRaises(ValueError):
                rosen_lean.certificate(m)

    def test_tamper(self):
        for k in ("input", "sensor", "curves", "model", "format", "signals", "status", "orders"):
            data = saved("demo")
            data[k] = None
            with self.assertRaises(ValueError):
                rosen.audit(data)
        with self.assertRaises(ValueError):
            rosen.observe(saved("demo"), {"mode": "sensor"})

    def test_files(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/rosen.json").read_text())
        ElementTree.parse(OUT / "signals.svg")
        for k in inputs():
            r = saved(k)
            self.assertEqual(z["results"][k], r)
            p = rosen_lean.certificate(r)
            self.assertEqual(p, (EX / (k + ".lean")).read_text())
            self.assertNotIn("sorry", p)
            self.assertEqual("theorem frequencies" in p, bool(r["model"]))
            self.assertEqual("theorem reading0" in p, bool(r["orders"]))
            s = r["sensor"] or {}
            self.assertEqual("theorem best" in p, bool(s.get("crossing")))
            self.assertEqual("theorem distinguishes" in p, s.get("status") == "separated")
            self.assertEqual("theorem impossible" in p, s.get("status") == "overlap")

    def test_figure(self):
        self.assertEqual(sum(saved("source")["points"]), 904)
        with self.assertRaises(ValueError):
            coordinates(b"modified")
        coarse = integrate(32, 2)
        fine = integrate(32, 4)
        self.assertEqual(coarse[0], (0, 1))
        self.assertLess(
            max(
                abs(u - v)
                for a, b in zip(coarse, fine, strict=True)
                for u, v in zip(a, b, strict=True)
            ),
            1e-7,
        )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as log:
            dest = Path(tmp) / "cross.json"
            out = Path(tmp) / "cross.lean"
            self.assertEqual(rosen.main([str(EX / "cross.toml"), "--json", str(dest)]), 0)
            self.assertEqual(rosen.main(["--replay", str(dest), "--emit", str(out)]), 0)
            self.assertEqual(rosen.main(["--audit", str(dest)]), 0)
            self.assertEqual(
                rosen.main(["--resume", str(dest), "--read", str(EX / "touch.toml")]), 0
            )
            self.assertIn("theorem best", out.read_text())
            self.assertIn("CERTIFICATES_CHECKED", log.getvalue())
            self.assertIn("overlap", log.getvalue())
