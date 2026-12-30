import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import sqrt
from pathlib import Path
from random import Random
from xml.etree import ElementTree

from physics_cas import commands, lab, opacity, opacity_lean
from physics_cas.casimir_shells import shells
from physics_cas.opacity_cover import cover, envelope, strict, table
from physics_cas.opacity_frames import candidates, frames, threshold
from physics_cas.opacity_uniform import reduced, response
from research.opacity_audit import counts, packed, peak
from research.opacity_checks import PROOFS, validate
from research.opacity_figure import figure
from research.opacity_inputs import EX, FLOW, OUT, ROOT, demo, inputs, load


def saved(name):
    return json.loads((OUT / f"{name}.json").read_text())


def example(**kw):
    return opacity.study(demo() | kw)["rows"][0]


class Trace(unittest.TestCase):
    def test_weighted_overlaps(self):
        for d in (1, 2, 3):
            for f in frames(d, 5, Q("0.8"), "weighted")[::3]:
                a = {}
                for p in product(range(-2, 3), repeat=d):
                    k = sum(j * j for j in p)
                    if 0 < k <= f.degree:
                        a[p] = f.weights[k - 1]
                self.assertEqual(sum(a.values()), f.norm)
                self.assertEqual(sum(sum(x * x for x in p) * w for p, w in a.items()), f.moment)
                result = {}
                for i, x in a.items():
                    for j, y in a.items():
                        if i != j:
                            t = tuple(u - v for u, v in zip(i, j, strict=True))
                            result[t] = result.get(t, 0) + x * y

                def mult(p, degree=f.degree):
                    return 1 + Q(sum(h * h for h in p), 4 * degree) / Q("0.8") ** 2

                self.assertEqual(f.loss, max(w * mult(p) for p, w in a.items()))
                self.assertEqual(f.overlap, max(w * mult(p) for p, w in result.items()))

    def test_product_count(self):
        for d in (1, 3, 6, 9):
            v, _, meta = packed(d, 8)
            self.assertEqual(v, counts(d, 8))
            self.assertEqual(tuple(v), shells(d, 8))
            n = sum(v) - 1
            self.assertEqual(n * (n - 1), meta["ordered_pairs"])

    def test_weighted_basis(self):
        for f in frames(3, 6, Q(2), "weighted"):
            self.assertEqual(f.weights[-1], 1)
            self.assertTrue(all(w >= 1 for w in f.weights))
            peak(3, 6, f.record() | {"reach": "2"}, Q(1))

    def test_center(self):
        def obj(f, t, T, c):
            g = c + sum(n * max(0, w - t) ** 2 for n, w in zip(f.sizes, f.weights, strict=True))
            return float(t * T) + sqrt(T * g)

        for f in frames(3, 4, Q(1), "weighted"):
            for T, c in ((Q("1.2"), Q(0)), (Q(4), Q("0.05")), (Q(9), Q(800))):
                t = threshold(f, T, c)
                self.assertGreaterEqual(t, 0)
                best = min(obj(f, j * f.weights[0] / 30, T, c) for j in range(31))
                self.assertLessEqual(obj(f, t, T, c), best + 1e-10)

    def test_cauchy(self):
        # A positive contraction obtained from rotations of independent
        # two-dimensional blocks. The centered estimate must dominate the trace.
        rng = Random(980)
        for _ in range(300):
            a, b, h, t = [rng.random() * 5 for _ in range(4)]
            d, e, s = [rng.random() for _ in range(3)]
            x = d * s + e * (1 - s)
            y = e * s + d * (1 - s)
            z = (d - e) * sqrt(s * (1 - s))
            V = max(0, a - t) ** 2 + max(0, b - t) ** 2 + 2 * h * h
            self.assertLessEqual(a * x + b * y + 2 * z * h, t * (d + e) + sqrt((d + e) * V) + 1e-11)

    def test_positive(self):
        a = candidates(6, 10, Q(1), "weighted", Q(1), Q(414))
        self.assertTrue(a)
        for t in a:
            self.assertGreater(t.gap, 0)
            self.assertEqual(t.active, t.frame.norm - t.frame.loss)
            self.assertGreaterEqual(t.maximum, 414 * t.center)
            self.assertGreaterEqual(
                (t.maximum - 414 * t.center) ** 2, 414 * (t.diagonal + t.frame.overlap)
            )
        self.assertEqual(candidates(1, 24, Q(1), "weighted", Q(1), Q(414)), ())


class Continuum(unittest.TestCase):
    def test_order(self):
        g = Q("6.67430e-11")
        m = Q("510998.952")
        for n in (4, 15, 19, 20, 30):
            e = envelope(n, g, Q("3e9"), m, Q(3), Q(0))
            self.assertGreater(e.start, 0)
            self.assertLessEqual(e.start, e.stop)
            self.assertGreaterEqual(e.stop ** (n + 2) * e.constant, Q("3e9") ** 2)
            if e.start < e.stop:
                self.assertGreaterEqual(e.cap * e.start**n * e.constant, m * m)
            for t in (Q(100), m, Q("3e9")):
                a, b = reduced(n, g, t)
                self.assertLess(a, b)
                self.assertLessEqual(t / b, e.stop)
                if a >= 3 * m:
                    self.assertLessEqual((m / b) ** 2, e.point(t / b)[1])

    def test_endpoint(self):
        e = envelope(20, Q("6.67430e-11"), Q(510998), Q(510999), Q(3), Q(1))
        self.assertEqual(e.start, e.stop)
        self.assertGreaterEqual(e.cap, e.start**2)
        self.assertEqual(cover(e, (), 3)["fraction"], None)
        self.assertGreater(strict(Q("0.64")), Q("0.8"))

    def test_all_witnesses(self):
        z = saved("demo")
        e = envelope(20, Q(z["gravity"]), Q(2341173137), Q("510998.952"), Q(3), Q(0))
        r = Q(z["mass_sq_ratio"])
        c, items = table(
            6, 18, "weighted", Q(1), Q(1), Q(1), Q(414), r, tuple(map(Q, demo()["reach"]))
        )
        self.assertEqual((c, len(items)), (z["positive"], z["kept"]))
        res = cover(e, items, 6)
        self.assertEqual(res, z["rows"][0]["search"])
        x = e.start
        for section in res["pieces"]:
            (l, _), (u, _) = section["endpoints"]
            self.assertEqual(Q(l), x)
            w = items[section["trial"]]
            for j in range(21):
                a = x + (Q(u) - x) * j / 20
                self.assertLess(w.at(*e.point(a)), Q(res["fraction"]) ** 2)
            x = Q(u)
        self.assertEqual(e.stop, x)
        self.assertLess(Q(res["fraction"]), Q(res["single"]))

    def test_depth(self):
        bounds = [Q(example(depth=h)["search"]["fraction"]) for h in range(7)]
        self.assertEqual(bounds, sorted(bounds, reverse=True))
        self.assertTrue(bounds[0] > Q("0.8") > bounds[-1])

    def test_weight_and_probe(self):
        self.assertEqual(example(reach=[1])["status"], "open")
        self.assertEqual(example(probe="1/2")["status"], "open")
        self.assertEqual(example(direct="1/100")["status"], "excess")
        self.assertLess(Q(example(direct="1/100")["search"]["fraction"]), Q("0.75"))

    def test_outside(self):
        d = demo()["geometry"] | {"momentum_ev": 10}
        self.assertEqual(example(geometry=d)["flat"]["status"], "outside")
        self.assertEqual(example(momentum_floor=10**9)["flat"]["status"], "outside")
        d = demo()["geometry"] | {"wrapped": 1}
        r = example(geometry=d)
        self.assertEqual(r["flat"]["status"], "open")
        self.assertIsNone(r["search"]["fraction"])

    def test_torus(self):
        sizes = shells(6, 10)
        self.assertEqual(response(Q(1), sizes, Q(1), Q(1), True)[0], 0)
        for z in (Q("1.001"), Q(2), Q("3.5"), Q(7)):
            x = response(z, sizes, Q(1), Q(1), True)[0]
            y = response(z, sizes, Q(1), Q(1), False)[0]
            self.assertTrue(x >= y > 0)
            self.assertLess(x - y, Q("1e-11"))


class Lifecycle(unittest.TestCase):
    def test_invalid(self):
        for bad in (
            {"max_degree": 0},
            {"max_degree": True},
            {"max_degree": 25},
            {"axes": 7},
            {"strategy": "bad"},
            {"depth": -1},
            {"depth": 9},
            {"electron_ev": [2, 1]},
            {"gravity_floor": 0},
            {"momentum_floor": -1},
            {"probe": 0},
            {"probe": 2},
            {"stiffness": 0},
            {"inverse_alpha": 0},
            {"direct": -1},
            {"absorption": 0},
            {"reach": []},
            {"reach": [1, 3, 2]},
            {"reach": [1, 1]},
            {"reach": [2]},
            {"source": {}},
            {"sectors": ["weak"]},
            {"fraction": 0},
            {"unknown": 8},
        ):
            with self.assertRaises(ValueError, msg=str(bad)):
                example(**bad)
        for bad in (
            {"dimension": 1},
            {"wrapped": True},
            {"gravity": 0},
            {"log_radius": "0.3"},
            {"momentum_ev": 0},
            {"dimension": -3},
            {"unknown": 0},
        ):
            with self.assertRaises(ValueError):
                example(geometry=demo()["geometry"] | bad)

    def test_reject_parent(self):
        for fn in [opacity.generate, opacity.observe]:
            with self.assertRaises(ValueError):
                fn({}, demo())
            with self.assertRaises(ValueError):
                fn(saved("demo"), {"source": {}})
        with self.assertRaises(ValueError):
            opacity.observe(saved("demo"), {})
        with self.assertRaises(ValueError):
            opacity.study(load("allplusflip0") | {"source": {"scope": "passing"}})

    def test_sector_identity(self):
        s = saved("allplusflip1")["input"]
        for sectors in ([], ["color", "weak"], ["weak", "weak"], ["missing"]):
            with self.assertRaises(ValueError, msg=str(sectors)):
                opacity.study(s | {"sectors": sectors})

    def test_open_and_counterexample(self):
        for k, status in [
            ("plain", "loud"),
            ("normal", "loud"),
            ("early", "quiet"),
            ("near", "quiet"),
            ("rigid", "quiet"),
        ]:
            r = opacity.replay(OUT / f"{k}.json")["rows"][0]
            self.assertEqual(r["flat"]["status"], status)
            lo, hi = map(Q, r["flat"]["crossing"])
            self.assertLess(hi - lo, Q("1e-8"))
            self.assertLess(lo, Q(r["search"]["fraction"]))

    def test_mutations(self):
        z = saved("demo")
        for key in ("positive", "mass_sq_ratio", "ratio_limit", "status"):
            with self.assertRaises(ValueError):
                opacity.audit(z | {key: None})
        for key in ("pieces", "witnesses", "fraction", "single"):
            t = deepcopy(z)
            t["rows"][0]["search"][key] = None
            with self.assertRaises(ValueError):
                opacity_lean.certificate(t)
        for path, field in (("flat", "upper_terms"), ("envelope", "constant")):
            t = deepcopy(z)
            del t["rows"][0][path][field]
            with self.assertRaises(ValueError):
                opacity.audit(t)

    def test_reports(self):
        r = json.loads((ROOT / "reports/workflow/opacity.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        meta = validate(r)
        self.assertEqual(meta, saved("controls"))
        svg = figure(r, meta)
        self.assertEqual(svg, (OUT / "scales.svg").read_text())
        ElementTree.fromstring(svg)
        for k in inputs():
            self.assertEqual(lab.encode(r[k]), (OUT / f"{k}.json").read_text())

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            p = opacity_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("Opacity.centered", p)
            self.assertIn("decide +kernel", p)
            if k != "few":
                self.assertIn("Opacity.Covers", p)
                self.assertIn("apply Opacity.certified", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "demo.json"
            p = Path(d) / "demo.lean"
            self.assertEqual(
                opacity.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(opacity.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertIn("excess", stream.getvalue())
            self.assertEqual(opacity.main(["--resume", str(j), "--read", str(EX / "half.toml")]), 0)
            self.assertIn("open", stream.getvalue())
