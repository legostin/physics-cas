import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
from xml.etree import ElementTree

from physics_cas import commands, lab, phase, phase_lean, workflow
from physics_cas.mixing_cover import Row
from physics_cas.phase_bounds import balance, contrast, pair
from physics_cas.phase_cover import (
    TAU,
    UNIT,
    bound,
    conflict,
    cosine_upper,
    crest,
    decode,
    divide,
    lines,
)
from physics_cas.phase_cover import tests as compile_rows
from research.phase_audit import box_at, check_band, ctx, value
from research.phase_checks import PROOFS, validate
from research.phase_figure import figure
from research.phase_inputs import (
    EX,
    FLOW,
    LABELS,
    OUT,
    ROOT,
    WINDOWS,
    demo,
    inputs,
    load,
)


def saved(name):
    return json.loads((OUT / f"{name}.json").read_text())


class PhaseBox(unittest.TestCase):
    def test_cosine(self):
        for j in [TAU * i // 2000 for i in range(1001)]:
            z = ctx.cos(ctx.mpf(j) / UNIT)
            a = ctx.mpf(cosine_upper(j)) / UNIT
            self.assertGreaterEqual(a, z)
            self.assertLess(a - z, ctx.mpf("2e-10"))
        for bad in (-1, True, TAU):
            with self.assertRaises(ValueError):
                cosine_upper(bad)

    def test_phase_wrap(self):
        rng = Random(95)
        self.assertEqual(crest(Q(-1, 10), Q(1, 10)), UNIT)
        self.assertEqual(crest(Q(1, 2), Q(2)), UNIT)
        for _ in range(120):
            t = Q(rng.randrange(-50000, 50000), 601)
            h = Q(rng.randrange(0, 500), 1200)
            u = ctx.mpf(crest(t, h)) / UNIT
            for x in (t - h, t, t + h):
                self.assertLessEqual(ctx.cos(2 * ctx.pi * value(x)), u)
        with self.assertRaises(ValueError):
            crest(Q(0), Q(-1))

    def test_subdivision(self):
        for t in saved("lower")["tests"]:
            b = phase.parse_band(t["band"])
            self.assertEqual(b.record(), t["band"])
            for path, _ in t["cells"]:
                actual = decode(b.domain(), Q(245), path)
                self.assertEqual(actual, box_at(b.domain()[:2], path, Q(245)))
                self.assertLess(actual[0], actual[1])
                self.assertLess(actual[2], actual[3])
        with self.assertRaises(ValueError):
            decode(b.domain(), Q(245), "z")

    def test_boundary(self):
        b = phase.parse_band(demo()["bands"][0])
        u, v = divide(b.domain(), Q(1))
        self.assertEqual(u[1], v[1])
        self.assertEqual(u[3], v[2])
        u, v = divide(b.domain(), Q(10000))
        self.assertEqual(u[1], v[0])

    def test_opposing(self):
        pair1 = ((3, 2, 0), (0, 0, 1))
        pair2 = ((-1, -2, 2),)
        proof = conflict((pair1, pair2), 10)
        self.assertEqual(len(proof), 1)
        self.assertGreater(bound(proof, 10), 0)
        z = conflict(([(4, 2, 0), (-1, -2, 1)], [(0, 0, 2)]), 10)
        self.assertEqual(len(z), 2)
        self.assertEqual(bound(z, 10), Q(3, 2))
        self.assertIsNone(conflict(([(4, 2, 0), (-4, -2, 1)], [(0, 0, 2)]), 2))

    def test_complete_amplitude(self):
        rng = Random(9501)
        for _ in range(450):
            v = [
                [(rng.randint(-15, 15), rng.randint(-8, 8), j) for j in range(5)] for _ in range(2)
            ]
            B = Q(rng.randint(1, 19), 7)
            lo, hi = 0, B
            for (d, c, _), (y, h, _) in product(*v):
                p, q = d + y, c + h
                if q > 0:
                    lo = max(lo, Q(p, q))
                if q < 0:
                    hi = min(hi, Q(p, q))
                if not q and p > 0:
                    hi = -1
            witness = conflict(v, B)
            self.assertEqual(witness is None, lo <= hi)
            if witness:
                self.assertGreater(bound(witness, B), 0)

    def test_full_exposure(self):
        model = demo()
        for z in ("lower", "upper"):
            for b in (1, 3):
                w = model | {"direction": z, "baseline": [-25, b] if z == "lower" else [b, 25]}
                # One extreme time per window gives the requested slope and unit cosine.
                w["windows"] = [
                    [t, "1/4", str(1 + b * t), s, "a"] for t in (0, 1, 2, 3) for s in (-1, 1)
                ]
                self.assertEqual(phase.study(w)["status"], "open")

    def test_endpoint_only(self):
        w = demo()
        w["windows"] = [[0, 0, 0, -1, "a"], ["0.8", "0.2", 2, 1, "a"]]
        w["bands"] = [{"period": [1, 1], "amplitude": 1, "origin": 0, "error": 0, "drive": 0}]
        w["baseline"] = [-5, 2]
        # a=0, b=2, zero amplitude reaches the lower threshold only at t=1.
        self.assertEqual(phase.study(w)["status"], "open")

    def test_known_motion(self):
        band = {"period": [5, 7], "amplitude": "5/2", "drive": 0, "error": 0, "origin": 0}
        v = demo() | {"bands": [band], "baseline": [-22, 1], "spread": 2, "windows": []}
        for t, h, j in ((-4, 1, 1), (-1, 2, -1), (0, 1, 1), (9, 2, -1), (17, 1, 1)):
            x = t + h
            y = 2 + x + j + Q(5, 2) * round(2 * ctx.cos(2 * ctx.pi * x / 6)) / 2
            v["windows"].extend([[t, h, str(y), s, str(j)] for s in (-1, 1)])
        self.assertEqual(phase.study(v)["status"], "open")

    def test_sides(self):
        for k in ("lower", "upper"):
            w = saved(k)
            t = w["tests"][0]
            b = phase.parse_band(t["band"])
            rows, slopes, j, pivot, _ = phase.setup(w["input"])
            table = compile_rows(rows, b, slopes, j)
            for path, pairs in t["cells"][::13]:
                a, d = lines(table, decode(b.domain(), pivot, path))
                by = {i: (x, r) for x, r, i in a + d}
                for x, r, u, v in pairs:
                    self.assertEqual((x, r), (by[u][0] + by[v][0], by[u][1] + by[v][1]))
                self.assertGreater(bound(pairs, b.limit), 0)


class Geometry(unittest.TestCase):
    def test_basin(self):
        for j in range(1, 101):
            q = Q(j, 100)
            mu, t, b = balance(q)
            self.assertLessEqual(value(mu) * ctx.acos(1 - value(q) / 2) ** 2, value(q))
            self.assertLessEqual(q, t * mu)
            self.assertLessEqual(b, mu)
            self.assertGreater(b, Q("0.86"))
        for bad in (0, -1, Q("1.01")):
            with self.assertRaises(ValueError):
                balance(bad)

    def test_calibration(self):
        rows = list(map(Row.load, WINDOWS))
        (g, p), (c, t) = contrast(rows, Q(0))
        self.assertEqual(c, Q(5387881, 416574900))
        self.assertEqual(g, Q(1367850067, 53701000))
        self.assertEqual([LABELS[i] for i in p], ["r009", "r080", "laserTwo"])
        self.assertEqual(contrast(rows, Q(1)), ((g - 1, p), (c, t)))
        self.assertIsNone(pair(rows, Q(70), 1, 0))
        self.assertIsNone(pair(rows[:1], 0, 0, 0))

    def test_physics(self):
        z = saved("lower")["reduction"]
        self.assertEqual([r["frequency"] for r in z["cases"]], [4, 8, 8, 8, 16])
        self.assertEqual([r["band"]["amplitude"] for r in z["envelopes"]], ["31", "62", "62", "66"])
        for r in z["cases"]:
            l, h = map(Q, r["global"]["period"])
            self.assertGreater(l, Q("5.49"))
            self.assertLess(h, 449)
            if "hard" in r:
                self.assertEqual(r["hard"]["walks"], [[192, 0, 0]])
        for v in z["envelopes"]:
            b = phase.parse_band(v["band"])
            for e in v["entries"]:
                self.assertLessEqual(Q(e["drive"]), b.drive)
                self.assertLessEqual(Q(e["error"]), b.error)
                self.assertLessEqual(Q(e["amplitude"]), b.limit)

    def test_pair_sign(self):
        for k in ("lower", "upper", "common", "tighter"):
            w = saved(k)
            rows, _, _, _, _ = phase.setup(w["input"])
            for c in w["reduction"]["cases"]:
                for key in ("constraint", "far", "high"):
                    if key in c:
                        p = c[key]
                        i, j = (rows[t] for t in p["indices"])
                        b, A, J = map(Q, (p["slope"], p["amplitude"], p["jump"]))
                        for x, y in product((-1, 1), repeat=2):
                            dt = i.t + x * i.width - j.t - y * j.width
                            self.assertGreater(dt, 0)
                            self.assertGreaterEqual(i.y - j.y - 2 * A - J - b * dt, Q(p["margin"]))

    def test_existence(self):
        for name in ("dualA", "dualB", "square", "double"):
            z = json.loads((ROOT / f"reports/pendulum/all{name}.json").read_text())
            b = Q(z["input"]["initial"]["drift"])
            self.assertTrue(Q("0.0014") < b < Q("0.05"))

    def test_open_controls(self):
        for name in ("large", "early", "reduced", "few", "wide", "exact"):
            z = saved(name)
            self.assertEqual(z["status"], "open")
            self.assertNotIn("strict", z)
            if "tests" in z:
                self.assertTrue(any("unresolved" in v for v in z["tests"]))

    def test_truncated_range(self):
        p = saved("lower")
        for segs in ([[6, 460, 80]], [[5, 200, 80]]):
            self.assertEqual(phase.observe(p, {"segments": segs})["by"], "range")

    def test_data(self):
        for opts in (
            {"direction": "left"},
            {"spread": -1},
            {"extra": []},
            {"pivot": 0},
            {"limit": True},
            {"sampling": "every"},
            {"bands": []},
            {"windows": []},
            {"baseline": [1, 1]},
            {"windows": [[0, 1, 2, 1, "g"]] * 3},
        ):
            with self.assertRaises(ValueError):
                phase.study(demo() | opts)
        for segs in ([], [[2, 1, 3]], [[0, 1, 0]], [[1, 2, 0], [3, 7, 0]], [[1, 2]]):
            with self.assertRaises(ValueError):
                phase.segments(segs)
        for change in (
            {"period": [-1, 2]},
            {"drive": -1},
            {"amplitude": 0},
            {"error": -1},
            {"unused": 0},
        ):
            with self.assertRaises(ValueError):
                phase.parse_band(demo()["bands"][0] | change)

    def test_parent(self):
        for fn in (phase.generate, phase.observe):
            with self.assertRaises(ValueError):
                fn({}, load("lower"))
            with self.assertRaises(ValueError):
                fn(saved("demo"), {"source": {}})
        with self.assertRaises(ValueError):
            phase.observe(saved("demo"), {})

    def test_tamper(self):
        z = saved("demo")
        for name in ("input", "tests", "strict"):
            q = deepcopy(z)
            q[name] = None
            with self.assertRaises(ValueError):
                phase.audit(q)
        del z["tests"][0]["cells"][0]
        with self.assertRaises(ValueError):
            phase_lean.certificate(z)

    def test_independent(self):
        z = saved("lower")
        t = z["tests"][0]
        t["cells"][0][1][0][0] += 10**15
        with self.assertRaises(ValueError):
            check_band(t, z["input"])
        t["cells"].pop(0)
        with self.assertRaises(ValueError):
            check_band(t, z["input"])

    def test_integration(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/phase.json").read_text())
        r = z["results"]
        metadata = validate(r)
        self.assertEqual(metadata, saved("controls"))
        svg = figure(r, metadata)
        self.assertEqual(svg, (OUT / "windows.svg").read_text())
        ElementTree.fromstring(svg)
        for k in inputs():
            self.assertEqual(r[k], saved(k))

    def test_certificates(self):
        for k in PROOFS:
            p = phase_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            if k in ("common", "lower", "upper", "tighter"):
                self.assertIn("PhaseLaw.Tree.ok", p)
                self.assertIn("decide +kernel", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "a.json"
            p = Path(d) / "a.lean"
            self.assertEqual(
                phase.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertIn("bounded", stream.getvalue())
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(phase.main(["--audit", str(j)]), 0)
            self.assertEqual(
                phase.main(["--resume", str(OUT / "demo.json"), "--read", str(EX / "wide.toml")]), 0
            )
            self.assertIn("open", stream.getvalue())
