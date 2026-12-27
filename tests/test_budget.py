import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos, sin
from pathlib import Path
from random import Random

from physics_cas import budget, budget_lean, commands, workflow
from physics_cas.budget_fit import (
    Witness,
    bound,
    collect,
    fixed,
    observations,
    rank,
    robust,
)
from research.budget_checks import PROOFS, controls
from research.budget_figure import figure
from research.budget_inputs import ROOT, UNIT, archived, local
from research.budget_source import losses

REPORT = ROOT / "reports/budget"


def saved(name):
    return json.loads((REPORT / f"{name}.json").read_text())


class CurvatureTests(unittest.TestCase):
    def test_parabola(self):
        spec = local()["toy"]
        x = budget.study(spec)
        self.assertEqual(x["positive"], 10)
        self.assertEqual([t["lower"] for t in x["levels"]], ["2"] * 3)
        spec["readings"] = [[1000 + t, 125 + 31 * t - y, d] for t, y, d in spec["readings"]][::-1]
        self.assertEqual(budget.study(spec)["levels"][2]["lower"], "2")

    def test_interior(self):
        v = fixed(Q(0), Q(5), Q(1), Q(4), Q(1), Q(4))
        self.assertEqual(
            (v.value, v.upper, v.middle, v.location), (Q(18, 25), Q(18, 25), Q(5, 3), "interior")
        )
        r = fixed(Q(0), Q(5), Q(1), Q(4), Q(2), Q(3))
        self.assertLess(r.value, r.upper)
        self.assertLess(r.upper - r.value, Q(1, 10**26))
        self.assertLessEqual((r.value * 25 / 2 - 5) ** 2, 24)
        self.assertGreaterEqual((r.upper * 25 / 2 - 5) ** 2, 24)

    def test_negative_height(self):
        w = Witness.parse([[0, 1, 2], 1, -1, 6, 0, 1, 3, 4, 5, 6])
        self.assertGreater(Q(bound(w)["lower"]), 0)
        self.assertIsNone(bound(Witness.parse([[0, 1, 2], 1, -2, 1, 0, 1, 3, 4, 5, 6])))

    def test_random_enclosures(self):
        rng = Random(930110)
        for _ in range(150):
            a, c = [rng.randrange(-5, 10) for _ in range(2)]
            w = Witness.parse([[4, 5, 3], -1, a, c, -2, 0, 1, 5, 6, 8])
            z = bound(w)
            if z:
                lo, hi = map(Q, (z["lower"], z["attained"]))
                l, m, r = map(Q, z["corner"])
                self.assertEqual(hi, 2 * (a / (m - l) + c / (r - m)) / (r - l))
                for l, m, r in product(range(-2, 1), range(1, 6), range(6, 9)):
                    self.assertLessEqual(lo, 2 * (Q(a, m - l) + Q(c, r - m)) / (r - l))

    def test_brute_force_at_points(self):
        rng = Random(91054)
        for _ in range(36):
            rows = [[t, rng.randint(-6, 9), rng.randint(1, 3)] for t in range(9)]
            rng.shuffle(rows)
            limit = Q(rng.randrange(6), 4)
            r = rank(collect(observations(rows, limit, Q(0))))
            expected = {}
            for x, y, z in combinations(sorted(rows), 3):
                d, e = y[0] - x[0], z[0] - y[0]
                height = abs((d + e) * y[1] - e * x[1] - d * z[1]) - limit * (
                    (d + e) * y[2] + e * x[2] + d * z[2]
                )
                if height > 0:
                    expected[(rows.index(x), rows.index(y), rows.index(z))] = (
                        2 * height / (d * e * (d + e))
                    )
            self.assertEqual({tuple(v["witness"][0]): Q(v["lower"]) for v in r}, expected)

    def test_erasures(self):
        rng = Random(81660)
        for _ in range(30):
            rows = [[t, rng.randint(-12, 12), 1] for t in range(rng.randint(3, 12))]
            records = rank(collect(observations(rows, Q(2), Q(1, 10))))
            for q in range(3):
                low, bad, used = robust(records, q)
                self.assertEqual(low, losses(records, len(rows), q)[0])
                self.assertLessEqual(len(bad), q)
                subset = [s for s in records if set(s["witness"][0]).isdisjoint(bad)]
                self.assertEqual(low, Q(subset[0]["lower"]) if subset else 0)
                self.assertEqual(robust(used, q)[0], low)
                for j in range(len(used)):
                    self.assertLess(robust(used[:j] + used[j + 1 :], q)[0], low)

    def test_overlap(self):
        data = [[0, 0, 1], [1, 80, 1], [2, 0, 1]]
        self.assertEqual(budget.study({"readings": data, "jitter": "1/2"})["positive"], 0)
        self.assertEqual(budget.study({"readings": data, "jitter": "49/100"})["positive"], 1)

    def test_time_uncertainty(self):
        toy = local()["toy"]
        values = [
            Q(budget.study(toy | {"jitter": v})["levels"][0]["lower"])
            for v in ("0", "0.1", "0.4", "1")
        ]
        self.assertEqual(values, sorted(values, reverse=True))

    def test_replay_witness(self):
        rows = observations(local()["toy"]["readings"], Q(0), Q(0))
        for w in collect(rows):
            self.assertEqual(w, Witness.parse(w.record()))

    def test_bad_input(self):
        toy = local()["toy"]
        for bad in [
            {"jitter": -1},
            {"multiplier": -2},
            {"readings": []},
            {"readings": [[1, 1, 0]] * 3},
            {"readings": [[2, 1, 1, 1, 1]] * 3},
            {"losses": True},
            {"losses": 3},
            {"response": 0},
            {"contrasts": []},
            {"law": {}},
            {"field": {}},
            {"guess": 1},
        ]:
            with self.assertRaises(ValueError):
                budget.study(toy | bad)
        for w in [
            [0, 1],
            [[1, 2, 1], 1, 0, 0, 0, 1, 2, 3, 4, 5],
            [[1, 2, 3], True, 0, 0, 0, 1, 2, 3, 4, 5],
            [[1, 2, 3], -1, 0, 0, 0, 1, 1, 3, 4, 5],
        ]:
            with self.assertRaises(ValueError):
                budget.study({"contrasts": [w]})
        with self.assertRaises(ValueError):
            budget.study({"contrasts": [], "jitter": 1})


class EnergyTests(unittest.TestCase):
    def test_ratio(self):
        for i in range(100):
            x = Q(i, 13)
            u = budget.minimum_ratio(x)
            if x <= 1:
                self.assertEqual(u, 1)
            else:
                self.assertLessEqual((u + 1 / u) / 2, x)
                u += Q(1, 10**24)
                self.assertGreater((u + 1 / u) / 2, x)

    def test_exact_boundary(self):
        r = budget.study(local()["toy"])
        for g, label in [(2, "unresolved"), ("1.99", "refuted"), (3, "unresolved")]:
            t = budget.observe(r, {"law": {"gain": g, "norm": 1, "ratio": 1, "fraction": 1}})
            self.assertEqual(t["status"], label)
        for key, value in [
            ("ratio", 0),
            ("gain", 0),
            ("norm", -1),
            ("fraction", 2),
            ("fraction", -1),
        ]:
            x = local()["pure"]
            x["law"][key] = value
            with self.assertRaises(ValueError):
                budget.observe(r, x)

    def test_zero_signal(self):
        for key in ("norm", "fraction"):
            spec = local()["pure"]
            spec["law"][key] = 0
            for name in ("single", "loose"):
                r = budget.study(archived()[name] | spec)
                self.assertEqual(r["status"], "refuted" if name == "single" else "unresolved")
                self.assertEqual(r["test"]["ratio_lower"], None if name == "single" else "1")
                self.assertNotIn("None", budget_lean.certificate(r))

    def test_real_mixed_modes(self):
        # A common increase of both masses leaves the optimal bound unchanged.
        for a, b in [(1, 1), (2, 4), (1, 100), (7, 700)]:
            for j in range(30):
                t = j / 11
                x, y = b * cos(a * t), a * cos(b * t)
                u, v = -a * b * sin(a * t), -a * b * sin(b * t)
                energy = u * u + v * v + (a * x) ** 2 + (b * y) ** 2
                curvature = abs(2 * u * v - (a * a + b * b) * x * y)
                ratio = (a * a + b * b) / (2 * a * b)
                self.assertLessEqual(curvature / energy, ratio + 1e-11)
                if not j:
                    self.assertAlmostEqual(curvature / energy, ratio)

    def test_normalization(self):
        a = archived()
        s = budget.study(a["single"] | a["diagonal"])
        self.assertEqual(s["test"]["upper"], str(4 * UNIT / 100))
        self.assertAlmostEqual(float(Q(s["test"]["fraction_lower"])), 0.040642022)
        self.assertLess(Q(s["test"]["ratio_lower"]), 9)
        self.assertGreater(Q(s["test"]["ratio_lower"]), 8)
        self.assertEqual(budget.study(a["single"] | a["split"])["status"], "unresolved")

    def test_workflow(self):
        r = workflow.run(ROOT / "examples/workflow/budget.toml")
        self.assertEqual(r, json.loads((ROOT / "reports/workflow/budget.json").read_text()))
        self.assertEqual(controls(r["results"], saved("source")), saved("controls"))
        self.assertEqual(figure(saved("source")), (REPORT / "limits.svg").read_text())

    def test_replay_lean(self):
        for key in PROOFS:
            proof = budget_lean.certificate(saved(key))
            self.assertNotIn("sorry", proof)
            self.assertIn("BudgetLaw.across", proof)
            self.assertEqual(proof, (ROOT / f"examples/budget/{key}.lean").read_text())
        self.assertIn("b0 b1", budget_lean.certificate(saved("tight")))
        self.assertIn("constraints", budget_lean.certificate(saved("loose")))

    def test_audit(self):
        for key in ("tight", "diagonal", "catalog"):
            r = budget.replay(REPORT / f"{key}.json")
            v = deepcopy(r)
            v["levels"][0]["cover"][0]["witness"][0][0] = 100
            with self.assertRaises(ValueError):
                budget.audit(v)
        with self.assertRaises(ValueError):
            budget.observe(r, local()["mild"])
        with self.assertRaises(ValueError):
            budget.join(r, r, local()["field"])

    def test_cli(self):
        with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()):
            out = Path(folder) / "r.json"
            lean = Path(folder) / "p.lean"
            self.assertEqual(
                budget.main([str(ROOT / "examples/budget/single.toml"), "--json", str(out)]), 0
            )
            self.assertTrue(commands.replay_one(out)["ok"])
            self.assertEqual(budget.main(["--audit", str(out)]), 0)
            self.assertEqual(budget.main(["--replay", str(out)]), 0)
            self.assertEqual(
                budget.main(
                    [
                        "--resume",
                        str(out),
                        "--read",
                        str(ROOT / "examples/budget/pure.toml"),
                        "--emit",
                        str(lean),
                    ]
                ),
                0,
            )
            self.assertEqual(lean.read_bytes(), (ROOT / "examples/budget/pure.lean").read_bytes())
