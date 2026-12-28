import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, drift, drift_lean, lab, workflow
from physics_cas.drift_bounds import angle, curvature, separate
from physics_cas.drift_cover import check_weights, kernel, sample, wave
from physics_cas.mixing_cover import Row
from research.drift_audit import audit, ctx, span
from research.drift_checks import PROOFS, validate
from research.drift_figure import figure
from research.drift_inputs import (
    EX,
    FLOW,
    LABELS,
    OUT,
    ROOT,
    WINDOWS,
    demo,
    inputs,
)


def saved(key):
    return json.loads((OUT / f"{key}.json").read_text())


class Comparison(unittest.TestCase):
    def test_integral(self):
        for i in range(1, 101):
            for w in (Q(1, 17), Q(3, 2), Q(40)):
                x = Q(i * i, 30)
                cap = ctx.mpf(str(kernel(x, w)))
                for j in (1, 2, 13):
                    v = ctx.mpf(str(j * w))
                    self.assertLessEqual(span(v * ctx.mpf(str(x))) / v**2, cap)

    def test_near_barrier(self):
        for q in (Q("1e-22"), Q("0.1"), Q(1), Q(2), Q("3.1"), Q("3.99")):
            limit = ctx.acos(1 - ctx.mpf(str(q)) / 2) ** 2
            self.assertLessEqual(limit, ctx.mpf(str(angle(q))))
        for t in (-1, 0, 4):
            with self.assertRaises(ValueError):
                angle(t)

    def test_trigonometry(self):
        for d in (Q(1, 23), Q(-12575, 217), Q(0), Q(10**20, 13)):
            f = Q(1, 60)
            c, s, e = wave(d, f)
            y = 2 * ctx.pi * ctx.mpf(str((d * f) % 1))
            self.assertLessEqual(abs(ctx.mpc(str(c), str(s)) - ctx.exp(ctx.j * y)), ctx.mpf(str(e)))

    def test_arcs(self):
        rows = tuple(map(Row.load, WINDOWS))
        t = sample(rows, (35, 2170), Q(10))
        self.assertEqual(len(t), 95)
        for i, r in enumerate(rows):
            x = [a for a in t if a.row == i]
            self.assertEqual((x[0].time, x[-1].time), (r.t - r.width, r.t + r.width))
            self.assertTrue(all(a.delta == a.time - (35, 2170)[a.arc] for a in x))
        for step in (Q("0.1"), Q("0.5")):
            with self.assertRaises(ValueError):
                sample(rows, (35,), step)

    def test_curvature(self):
        rows = tuple(map(Row.load, WINDOWS))
        y, ids = curvature(rows)
        self.assertEqual(y, Q(2672633, 196124760))
        self.assertEqual([LABELS[k // 2] for k in ids], ["r009", "r011", "r033"])
        self.assertLess(curvature(rows[:2] + rows[3:])[0], y)
        self.assertEqual(curvature(rows[:2])[0], 0)

    def test_short(self):
        z = saved("allFive")["reduction"]
        for case in ("short", "high"):
            section = z[case]
            a, t = map(Q, (section["amplitude"], section["period"]))
            for sign, b, p in zip((1, -1), (Q("0.01"), Q("0.03")), section["bounds"], strict=True):
                i, j = (Row.load(WINDOWS[v]) for v in p["pair"])
                l, h = map(Q, p["centers"])
                self.assertGreater(sign * (l - h), 0)
                self.assertGreater(Q(p["margin"]), 0)
                self.assertGreaterEqual(i.y - j.y - 2 * a - b * (l - h), Q(p["margin"]))
                for x, u in [(i, l), (j, h)]:
                    self.assertLessEqual(abs(u - x.t) + t / 4, x.width)
        self.assertIsNone(separate([Row.load(v) for v in WINDOWS], Q(500), Q(0), (0, 1)))

    def test_dual(self):
        t = sample(drift.setup(demo())[0], (0,), Q(1))

        def test(w, s=1):
            return check_weights(t, Q(1), Q(10), Q(0), Q(1), s, w)

        good = [(0, 1), (3, 1)]
        m, cost, dt = test(good)
        self.assertEqual(m, Q(1, 2))
        self.assertGreater(cost, 0)
        self.assertEqual(dt, Q(1, 2))
        self.assertIsNone(test(good, -1))
        for bad in ([], [(4, 1)], [(0, 1)], [(0, 1), (0, 1), (3, 2)], [(0, False)], [(1, -1)]):
            with self.assertRaises(ValueError):
                test(bad)

    def test_null(self):
        empty = demo() | {
            "windows": [[0, 0, 0, 1, "zero"], [10, 0, 0, -1, "zero"]],
            "baseline": [0, 2],
        }
        self.assertEqual(drift.study(empty)["status"], "open")

    def test_continuum(self):
        r = saved("demo")
        for c in r["tests"][0]["cuts"]:
            self.assertEqual(Q(c["until"]), 1 / Q("0.999"))
            self.assertEqual(Q(c["frequency"][0]), 1 / Q("1.001"))
            self.assertGreater(Q(c["cells"][0][-1]), 0)

    def test_genuine_solution(self):
        for p in (Q("0.999"), Q("1.0001"), Q("1.001")):
            # True signal a + b*t + cos(2πt/p), inside every tolerance.
            for b in (1, 3):
                rows = []
                for t in range(5):
                    c, _, e = wave(Q(t), 1 / p)
                    for s in (1, -1):
                        rows.append([t, 0, str(3 + b * t + c - s * e), s, "x"])
                self.assertEqual(drift.study(demo() | {"windows": rows})["status"], "open")

    def test_zero_length(self):
        model = demo()
        model["oscillators"][0].update(period=[1, 1], residual=0)
        self.assertEqual(drift.study(model)["status"], "bounded")

    def test_parameters(self):
        for change in (
            {"extra": 0},
            {"windows": []},
            {"baseline": [3, 3]},
            {"anchors": []},
            {"anchors": [1, 0]},
            {"sampling": "average"},
            {"limit": False},
            {"limit": 0},
            {"step": 0},
            {"spread": -1},
            {"oscillators": [{}]},
            {"oscillators": []},
            {"anchors": [1, 1]},
        ):
            with self.assertRaises(ValueError):
                drift.study(demo() | change)
        osc = demo()["oscillators"][0]
        for change in ({"period": [0, 6]}, {"amplitude": 0}, {"residual": -1}, {"extra": 1}):
            with self.assertRaises(ValueError):
                drift.parse_band(osc | change)

    def test_links(self):
        for fn, parent in (
            (drift.generate, {}),
            (drift.observe, {}),
            (drift.observe, saved("demo")),
        ):
            with self.assertRaises(ValueError):
                fn(parent, {"source": {}})
        with self.assertRaises(ValueError):
            drift.observe(saved("demo"), {})


class Physical(unittest.TestCase):
    def test_tubes(self):
        z = saved("allFive")["reduction"]
        for row in z["cases"]:
            self.assertIn(row["count"], (230, 252))
            for t in ("slow", "fast"):
                v = row[t]
                q, u, m = map(Q, (v["q"], v["angle"], v["efficiency"]))
                self.assertLessEqual(q, u * m)
                self.assertLess(q, 1)
                self.assertLess(u, 1)
                self.assertGreater(m, Q("0.92"))
                self.assertLess(Q(v["amplitude"]), 65)
                self.assertLess(Q(v["residual"]), Q("0.003"))

    def test_ablation(self):
        for k in ("large", "centers", "without", "few", "unresolved"):
            r = saved(k)
            self.assertEqual(r["status"], "open")
            self.assertNotIn("necessary_open_interval", r)
        few = saved("few")["tests"][0]["cuts"][0]
        self.assertLess(Q(few["until"]), Q(few["frequency"][1]))

    def test_unknown_calibration(self):
        r = saved("calibrated")
        self.assertEqual(r["necessary_open_interval"], ["1/1000", "2/25"])
        for i, _, y, s, _, _ in r["points"]:
            self.assertEqual(Q(y) + s * 5, Q(WINDOWS[i][2]))
        for t in r["tests"]:
            self.assertIn("amplitude_test", t["cuts"][1])

    def test_consistency(self):
        for k in ("dualA", "dualB", "square", "double"):
            report = json.loads((ROOT / f"reports/pendulum/all{k}.json").read_text())
            b = Q(report["input"]["initial"]["drift"])
            self.assertTrue(Q("0.01") < b < Q("0.03"))

    def test_rejected(self):
        s = saved("allFive")["input"]
        for x in (
            {"multiplicity": 0},
            {"picks": [s["picks"][0]] * 2},
            {"picks": []},
            {"split": [0, 1]},
            {"multiplicity": True},
            {"momentum_ev": [1, 10]},
        ):
            with self.assertRaises(ValueError):
                drift.study(s | x)

    def test_corruption(self):
        z = saved("demo")
        for name in ("points", "tests", "necessary_open_interval"):
            v = deepcopy(z)
            v[name].pop()
            with self.assertRaises(ValueError):
                drift.audit(v)
        z["tests"][0]["cuts"][0]["cells"][0][1][0][1] += 1
        with self.assertRaises(ValueError):
            drift_lean.certificate(z)

    def test_broken_cover(self):
        z = {k: saved(k) for k in ("allFive", "calibrated")}
        v = z["allFive"]["tests"][0]["cuts"][0]["cells"]
        v[0][0] = v[2][0]
        with self.assertRaises(ValueError):
            audit(z)

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/drift.json").read_text())
        r = z["results"]
        meta = validate(r)
        self.assertEqual(meta, saved("controls"))
        svg = figure(r, meta)
        ElementTree.fromstring(svg)
        self.assertEqual(svg, (OUT / "trend.svg").read_text())
        for k in inputs():
            self.assertEqual(r[k], saved(k))

    def test_certificates(self):
        for k in PROOFS:
            p = drift_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            if k in ("calibrated", "allFive"):
                self.assertIn("decide +kernel", p)
                self.assertIn("DriftLaw.sweep", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "a.json"
            p = Path(d) / "a.lean"
            self.assertEqual(
                drift.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertIn("bounded", stream.getvalue())
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(drift.main(["--audit", str(j)]), 0)
            self.assertEqual(
                drift.main(
                    ["--resume", str(OUT / "demo.json"), "--read", str(EX / "unresolved.toml")]
                ),
                0,
            )
            self.assertIn("open", stream.getvalue())
