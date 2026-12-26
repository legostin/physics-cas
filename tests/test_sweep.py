import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from math import cos, pi, sin
from pathlib import Path
from random import Random

from physics_cas import commands, sweep, sweep_lean, workflow
from physics_cas.cone import maximize
from physics_cas.dual_scale import integers, master, minimize
from physics_cas.sweep_basis import parse, periods, radius
from physics_cas.sweep_solver import POLYGON, forecast, open_forecast, threshold
from research.sweep_checks import FLOW
from research.sweep_controls import compare_proof, controls, source, validate
from research.sweep_figure import figure
from research.sweep_inputs import ROOT, archived, local

REPORT = ROOT / "reports/sweep"


def saved(key):
    return json.loads((REPORT / f"{key}.json").read_text())


class DualTests(unittest.TestCase):
    def test_integer_scale(self):
        v = (Q(1, 3), Q(5, 9), 2, Q(-2, 5))
        d, z = integers(v)
        self.assertEqual(d, 45)
        self.assertEqual(z, tuple(d * x for x in v))

    def test_cross_check(self):
        rng = Random(177235)

        def value():
            return Q(rng.randrange(-11, 12), rng.randrange(1, 8))

        for i in range(90):
            n = rng.randint(1, 22)
            free, positive = rng.randrange(4), rng.randrange(5)
            rows = []
            for _ in range(n):
                rows.append(
                    (
                        tuple(value() for _ in range(free)),
                        tuple(value() for _ in range(positive)),
                        abs(value()) + 1,
                        value(),
                    )
                )
            ans = minimize(rows, free)
            columns = [(*x, *(-v for v in x), *y, w) for x, y, w, u in rows]
            ref = maximize(columns, [0] * (2 * free + positive) + [1], [u for x, y, w, u in rows])
            self.assertTrue(ref.feasible)
            self.assertEqual(ans.scale, ref.value, i)
            self.assertTrue(all(w >= 0 for w in ans.weights))
            self.assertTrue(all(p > 0 for p in ans.prices.values()))
            for B, C, w, y in rows:
                a = sum(x * z for x, z in zip(ans.free, B, strict=True))
                b = sum(x * z for x, z in zip(ans.weights, C, strict=True))
                self.assertGreaterEqual(a + b + w * ans.scale, y)
            self.assertEqual(sum(p * rows[k][3] for k, p in ans.prices.items()), ans.scale)

    def test_conflicting_and_singular(self):
        a = minimize([((1, 2), (), 1, 3), ((-1, -2), (), 1, -1)] * 10, 2)
        self.assertEqual(a.scale, 1)
        self.assertEqual(a.free[0] + 2 * a.free[1], 2)
        self.assertEqual(minimize([((), (), 2, -1)], 0).scale, 0)

    def test_limits(self):
        for data in [[], [(1, 0, 1)], [(1, -1, 2)]]:
            with self.assertRaises(ValueError):
                master(data, 0)
        with self.assertRaises(ValueError):
            master([(1, 1)], 0, 0)

    def test_octagon(self):
        rng = Random(112)
        for _ in range(100):
            weights = [Q(rng.randrange(31), 10 ** rng.randrange(18, 23)) for r in POLYGON]
            x, y = [sum(w * v[i] for v, w in zip(POLYGON, weights, strict=True)) for i in (0, 1)]
            bound = radius(x, y)
            self.assertGreaterEqual(bound**2, x * x + y * y)
            self.assertLessEqual(bound, sum(weights))
        self.assertEqual(radius(Q(-7, 17), Q(0)), Q(7, 17))


class SweepTests(unittest.TestCase):
    def test_selection(self):
        r = sweep.study(local()["toy"])
        self.assertEqual(r["picked"], "4")
        self.assertEqual(r["probes"]["4"]["law"], {"affine": ["10", "2"], "wave": ["4", "3"]})
        self.assertEqual(r["scores"]["4"], "0")
        self.assertEqual(r["null"]["cost"], ["4", "4"])

    def test_freeze(self):
        init = sweep.study(local()["toy"])
        later = sweep.observe(init, local()["later"])
        wrong = sweep.observe(init, local()["inverted"])
        self.assertEqual(later["probes"], wrong["probes"])
        self.assertEqual(later["scores"], wrong["scores"])
        self.assertEqual(later["test"]["cost"], ["0", "0"])
        self.assertEqual(wrong["test"]["cost"], ["8", "8"])
        self.assertEqual(wrong["status"], "refuted")
        with self.assertRaises(ValueError):
            sweep.observe(wrong, local()["later"])

    def test_equal_but_distinct_periods(self):
        spec = {"periods": [12, 10, 2], "readings": [[0, 2, 1], [1, 2, 1], [9, 2, 1]]}
        r = sweep.study(spec)
        self.assertEqual(r["picked"], "2")
        self.assertEqual(r["null"]["cost"], ["0", "0"])

    def test_grid(self):
        probes, grid = periods({"grid": [2, 8, 3], "periods": [4]})
        self.assertEqual(probes, (4,))
        self.assertEqual(grid, (2, Q(8, 3), 4, 8))

    def test_spread_between_measures(self):
        r = sweep.study(
            {"periods": [4], "readings": [[0, 0, 1], [0, 4, 1], [1, -1, 1]], "drift": True}
        )
        self.assertEqual(r["probes"]["4"]["lower"], "2")
        self.assertEqual(r["probes"]["4"]["cost"], ["2", "2"])

    def test_point_band(self):
        spec = local()["toy"] | {"band": [4, 4], "target": 0}
        r = sweep.study(spec)
        self.assertEqual(r["band"]["lower"], "0")
        self.assertEqual(r["band"]["gaps"], [["4", "4"]])
        self.assertEqual(r["status"], "forecast")

    def test_inconsistent_pair_excludes_any_period(self):
        spec = {"band": [1, 100], "readings": [[0, 0, 1], [0, 5, 1]], "target": 2}
        r = sweep.study(spec)
        self.assertEqual(r["status"], "refuted")
        self.assertEqual(Q(r["band"]["lower"]), Q(5, 2))
        self.assertEqual(r["band"]["cells"], 1)
        v = sweep.study({"band": [1, 100], "target": 2, "cells": r["cells"]})
        self.assertEqual(v["band"], r["band"])

    def test_time_shift(self):
        base = local()["toy"]
        later = [[10**6 + t, y, w] for t, y, w in base["readings"]]
        other = base | {"readings": later, "reference": 10**6}
        self.assertEqual(sweep.study(base)["scores"], sweep.study(other)["scores"])

    def test_centroid(self):
        spec = {"readings": [[7, 0, 1, 6, 9], [0, 2, 1]], "jitter": "0.05"}
        s = parse(spec | {"centroid": True})
        a = Q(1, 40)
        g = s.design(a)[0]
        self.assertLess(g.error, parse(spec).design(a)[0].error)
        # X takes values -1 and 2 with mean zero.
        for fn, v in ((cos, g.c), (sin, g.s)):
            mean = (2 * fn(6 * 2 * pi / 40) + fn(9 * 2 * pi / 40)) / 3
            self.assertLess(abs(float(v) - mean), float(g.error))

    def test_all_times(self):
        s = parse({"readings": [[-5, 0, 1, -7, -3], [2, 3, 1]], "jitter": "0.25"})
        for f in (Q(1, 39), Q(1, 111)):
            g = s.design(f, Q(1, 400))[0]
            for t in [-7.25, -6, -5, -4, -2.75]:
                for u in (-1 / 400, 0, 1 / 400):
                    phase = 2 * pi * (float(f) + u) * t
                    self.assertLess(
                        (float(g.c) - cos(phase)) ** 2 + (float(g.s) - sin(phase)) ** 2,
                        float(g.error**2),
                    )

    def test_outside_grid(self):
        spec = {
            "readings": local()["toy"]["readings"],
            "periods": [3, 5],
            "drift": True,
            "band": [3, 5],
            "target": 0,
            "depth": 2,
        }
        r = sweep.study(spec)
        self.assertTrue(all(Q(c) > 0 for c in r["scores"].values()))
        self.assertTrue(any(Q(a) <= 4 <= Q(b) for a, b in r["band"]["gaps"]))
        self.assertEqual(r["band"]["status"], "unresolved")

    def test_restricted_amplitudes(self):
        rng = Random(354)
        for _ in range(12):
            readings = [[t, rng.randint(-5, 5), rng.randint(1, 3)] for t in range(8)]
            period = rng.randint(3, 14)
            s = parse({"readings": readings, "drift": True, "jitter": "0.01"})
            r = forecast(s, (Q(period),), (Q(period),))
            k = r["probes"][str(period)]
            self.assertLessEqual(Q(k["lower"]), Q(k["cost"][1]))
            self.assertLessEqual(Q(k["cost"][1]), Q(r["null"]["cost"][0]))
            for _ in range(20):
                a, b, m, v = [rng.randint(-12, 12) / 3 for i in range(4)]
                cost = max(
                    abs(a * cos(t * 2 * pi / period) + b * sin(t * 2 * pi / period) + m + v * t - u)
                    / w
                    for t, u, w in readings
                )
                self.assertGreaterEqual(cost + 1e-12, float(Q(k["lower"])))

    def test_no_secret_use(self):
        r = local()["toy"]
        s = parse(r)
        f = forecast(s, *periods(r))
        copy = deepcopy(f)
        open_forecast(parse(r, local()["inverted"]["readings"]), f)
        self.assertEqual(f, copy)

    def test_malformed(self):
        for change in [
            {"grid": [2, 1, 2]},
            {"periods": [0]},
            {"grid": [1, 2, False]},
            {"periods": [1, "1"]},
            {"drift": 1},
            {"centroid": "no"},
            {"depth": 0},
            {"target": 1},
            {"band": [3, 2], "target": 0},
            {"jitter": "-1/2"},
            {"readings": [[0, 0, 0], [1, 1, 1]]},
            {"readings": [[2, 0, 1, 0, 1], [1, 1, 1]]},
            {"opened": None},
            {"readings": [[1, 1, 1]]},
        ]:
            with self.assertRaises(ValueError):
                sweep.study(local()["toy"] | change)


class EvidenceTests(unittest.TestCase):
    def test_invalid_cell(self):
        for action in range(6):
            spec = archived()["long"]
            row = spec["cells"][1]
            if action == 0:
                row[1] = row[0]
            if action == 1:
                row[0] = "1/200"
            if action == 2:
                row[2][4] = "-1"
            if action == 3:
                row.pop()
            if action == 4:
                row[2][0] = "-1"
            if action == 5:
                spec["cells"].pop()
            with self.assertRaises(ValueError):
                sweep.study(spec)

    def test_equality_allowed(self):
        spec = archived()["span"]
        spec["target"] = str(min(threshold(c[2:]) for c in spec["cells"]))
        self.assertEqual(sweep.study(spec)["status"], "unresolved")

    def test_workflow(self):
        r = workflow.run(FLOW)
        self.assertEqual(r, json.loads((ROOT / "reports/workflow/sweep.json").read_text()))
        for key, v in r["results"].items():
            self.assertTrue(commands.replay_one(REPORT / f"{key}.json")["ok"])
            self.assertEqual(v, saved(key))

    def test_compilation(self):
        r = workflow.run(FLOW)["results"]
        meta = source()
        c = controls(r, meta)
        self.assertEqual(c, saved("controls"))
        self.assertEqual(c["worse"], 7)
        self.assertEqual(c["refuted"], 5)
        self.assertEqual(c["single_deletion"]["trials"], 94)
        self.assertEqual(c["single_deletion"]["null"], "256682311/134022888")
        self.assertEqual(figure(c, meta), (REPORT / "predictions.svg").read_text())
        self.assertGreater(Q(r["long"]["band"]["lower"]), 2)
        self.assertLess(Q(c["cost_all_periods"][1]), Q("1.9"))

    def test_bad_evidence(self):
        rec = source()["splits"]["70"]
        rec["test"]["comparison"] = "better"
        with self.assertRaises(ValueError):
            validate(rec)
        bad = saved("span")
        bad["band"]["lower"] = "3"
        with self.assertRaises(ValueError):
            sweep.audit(bad)

    def test_sources(self):
        results = workflow.run(FLOW)["results"]
        for name in (*results, "fixed"):
            data = (
                compare_proof(results, source())
                if name == "fixed"
                else sweep_lean.certificate(results[name])
            )
            self.assertEqual(data, (ROOT / f"examples/sweep/{name}.lean").read_text())
            self.assertNotIn("sorry", data)
            if name in ("long", "span"):
                self.assertIn("∀ f a b k", data)
                self.assertIn("by_cases", data)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as text:
            init = ROOT / "examples/sweep/toy.toml"
            path = Path(d) / "out.json"
            self.assertEqual(sweep.main([str(init), "--json", str(path)]), 0)
            self.assertEqual(
                sweep.main(["--resume", str(path), "--read", str(init.parent / "later.toml")]), 0
            )
            self.assertIn("better", text.getvalue())
            self.assertEqual(sweep.main(["--replay", str(REPORT / "long.json")]), 0)
            self.assertIn("refuted", text.getvalue())
