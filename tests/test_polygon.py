import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, lab, polygon, polygon_lean
from physics_cas.polygon_orbit import hilbert, identify, moment, orbit, period, witness
from physics_cas.polygon_response import classify, critical, mode
from physics_cas.shield_fourier import Group, schemes
from physics_cas.tension_rank import spaces
from physics_cas.torus_masks import translated
from research.polygon_audit import (
    burnside,
    ctx,
    direct,
    direct_pair,
    evaluate,
    laurent,
    real,
)
from research.polygon_checks import PROOFS, validate
from research.polygon_figure import figure
from research.polygon_inputs import EX, FLOW, OUT, ROOT, demo, inputs

G = Group(10, 1, 4)
R = identify(G)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def run(**kw):
    return polygon.study(demo() | kw)


class Rings(unittest.TestCase):
    def test_identify(self):
        for n in range(2, 33):
            count = 0
            for g in schemes(n):
                f = identify(g)
                if f is not None:
                    m = f["sides"]
                    self.assertEqual(m * 2, n)
                    self.assertEqual(sorted(v for r in f["rings"] for v in r), list(range(n)))
                    self.assertEqual(f["rings"][0][0], 0)
                    count += 1
            self.assertEqual(count, 4 if n >= 6 and n % 4 == 2 else 0)

    def test_sum_to_product(self):
        for k in ("demo", "polyscan1", "polyflip0", "polyflip1", "three", "seven", "nine"):
            t = saved(k)
            r = t["geometry"]
            m = r["sides"]
            nodes = Group.parse(t["scheme"]).nodes()
            for u, v in (("0.15", "-0.31"), ("3.33", "2.79")):
                U, V = ctx.mpf(u), ctx.mpf(v)
                P, Q0 = (V, U) if r["swap"] else (U, V)
                A, B = (P + r["reflect"] * Q0) / 2, (P - r["reflect"] * Q0) / 2
                for ring, f in zip(r["rings"], (ctx.cos, ctx.sin), strict=True):
                    for j, i in enumerate(ring):
                        a, b = nodes[i]
                        w = (
                            ctx.cos(U + 2 * ctx.pi * real(a)) + ctx.cos(V + 2 * ctx.pi * real(b))
                        ) / 2
                        self.assertLess(
                            abs(w - f(A) * f(B + 2 * ctx.pi * j / m)), ctx.mpf("1e-130")
                        )

    def test_translate(self):
        for v in ([0], [0, 2], [0, 5], [0, 1, 2, 3], [0, 2, 6, 8], [0, 1, 3, 7, 9]):
            first = orbit(G, R, v)
            for j in range(10):
                other = orbit(G, R, translated(G, v, j))
                for key in (
                    "status",
                    "rotation",
                    "permutations",
                    "orbit",
                    "mixed_power",
                    "mixed_product",
                    "inversion",
                ):
                    self.assertEqual(first[key], other[key])

    def test_reduction(self):
        for k in range(1, 7):
            for v in combinations(range(6), k):
                split = identify(Group(6, 1, 2))
                parts = [[int(i in v) for i in s] for s in split["rings"]]
                x, y = direct_pair(3, parts)
                self.assertLess(abs(x - evaluate(3, witness(parts))), ctx.mpf("1e-120"))
                self.assertLess(abs(y - evaluate(3, moment(parts)[1])), ctx.mpf("1e-120"))

    def test_period(self):
        self.assertEqual(period([0, 0, 0, 0, 0]), 1)
        self.assertEqual(period([0, 1, 0] * 3), 3)
        self.assertEqual(period([1, 1, 0, 1, 0]), 5)
        self.assertEqual(saved("nine")["masks"][0]["rotation"], 3)

    def test_mask_policies(self):
        for k, kind in [
            ("alone", "protected"),
            ("partial", "protected"),
            ("pair", "broken"),
            ("missed", "broken"),
            ("composite", "broken"),
        ]:
            r = polygon.replay(OUT / f"{k}.json")
            self.assertEqual(r["status"], kind)
            self.assertEqual(r["algebra"]["applies"], k == "alone")

    def test_least_mixing_degree(self):
        for m in (3, 5, 7, 9):
            for k in range(m):
                self.assertEqual(mode(m, k), 0)
            self.assertEqual(mode(m, m), Q(m * m, 2**m * factorial(m)))
            self.assertEqual(mode(m, 2 * m), Q(4 * m * m, 2 ** (2 * m) * factorial(2 * m)))

    def test_ranks(self):
        for m in range(3, 32, 2):
            h = hilbert(m, 100)
            self.assertEqual(h["dimensions"], burnside(m, 100))
            self.assertEqual(h["first_odd_local"], [m, 1])
            self.assertTrue(all(t >= 0 for t in h["ranks"]))
        for m in (3, 5, 7):
            self.assertEqual(laurent(m, 16), hilbert(m, 16)["dimensions"])

    def test_ranks_for_one_mask(self):
        a = hilbert(5, 12)["ranks"]
        for mask in demo()["masks"]:
            z = spaces(G, (tuple(mask),), 12)
            self.assertEqual([t["rank"] for t in z], a[1:])


class Response(unittest.TestCase):
    def test_unrounded(self):
        h = Q(1, 10000)
        z = critical(5, h)
        self.assertEqual(Q(z["limit"]), Q(1, factorial(9)))
        a, b = map(Q, z["gap"])
        self.assertLess(b - a, Q("3e-15"))
        self.assertEqual(float(1 - a * h**5), float(1 - b * h**5))
        self.assertGreater(direct((10, 1, 4), real(h), -1 + real(a * h**5)), 0)
        self.assertLess(direct((10, 1, 4), real(h), -1 + real(b * h**5)), 0)

    def test_limits(self):
        for m in range(3, 32, 2):
            for h in (Q(1), Q(1, 10000), Q("1e-28")):
                z = critical(m, h)
                a, b = map(Q, z["gap"])
                v = Q(z["limit"])
                self.assertTrue(0 < a <= v <= b)
                self.assertTrue(0 < Q(z["floor"]) < 1)
                self.assertTrue(b * h**m < 1)
                self.assertGreater(Q(z["A"][0]), 0)

    def test_response_curve(self):
        for m in (3, 5, 7):
            h = Q("1/4")
            edge = critical(m, h)
            for a, b, status in [
                (-7, -5, "negative"),
                (-3, -1, "negative"),
                (-1, -1, "negative"),
                (Q("-0.9"), Q("-0.1"), "positive"),
                (1, 200, "negative"),
                (0, 0, "zero"),
                (-1, 0, "open"),
                (-4, 3, "open"),
            ]:
                w = classify(m, h, (Q(a), Q(b)), edge)
                self.assertEqual(w["status"], status)
                if w["lower"]:
                    for s in (real(h), real(h) / 100, real(h) / 10**5):
                        for q in (a, b):
                            v = direct((2 * m, 1, m - 1), s, real(q))
                            self.assertGreaterEqual(
                                (1 if status == "negative" else -1) * v,
                                real(w["lower"]) * s ** w["power"],
                            )

    def test_large_scale(self):
        for m in (3, 5, 9):
            c = real(mode(m, m))
            for q in (2, 5, 7):
                for x in ("1", "3", "25", "100"):
                    s = ctx.mpf(x)
                    v = direct((2 * m, 1, m - 1), s, -q)
                    self.assertGreater(v, c * (q ** (m - 1) - q) * s**m)

    def test_swapped_sign(self):
        for k in ("polyscan0", "polyscan1", "polyflip0", "polyflip1"):
            r = saved(k)
            self.assertEqual(r["response"]["canonical"], ["-7", "-5"])
            self.assertEqual(r["chi_sign"], 1 if "scan" in k else -1)
            self.assertEqual(r["response"]["lower"], "775/192")

    def test_inherited_coupling(self):
        r = saved("polyscan0")
        self.assertEqual(r["input"]["coupling"], "inherit")
        v = polygon.observe(r, {"coupling": [0, 0]})
        self.assertEqual(v["chi_sign"], 0)
        with self.assertRaises(ValueError):
            polygon.observe(r, {"scale": "1/100"})
        with self.assertRaises(ValueError):
            polygon.generate(
                json.loads((ROOT / "reports/tension/demo.json").read_text()),
                {"masks": [], "degree": 20, "scale": "1/500", "coupling": "inherit"},
            )

    def test_custom_precision(self):
        self.assertEqual(run(degree=160)["algebra"]["dimensions"], burnside(5, 160))
        self.assertEqual(run(coupling=[-1, 1])["status"], "open")


class Lifecycle(unittest.TestCase):
    def test_invalid(self):
        for bad in [
            {"masks": []},
            {"masks": [None]},
            {"masks": [[2, 2]]},
            {"masks": [[5, 0]]},
            {"masks": [[False]]},
            {"masks": [[10]]},
            {"masks": [[0], [0]]},
            {"scheme": [90, 1, 2]},
            {"degree": True},
            {"degree": 0},
            {"degree": 170},
            {"scale": 0},
            {"scale": 1},
            {"scale": "1e-30"},
            {"coupling": "inherit"},
            {"coupling": [1]},
            {"coupling": [0, -1]},
            {"coupling": [0, False]},
            {"unknown": True},
            {"source": {"bad": 1}},
        ]:
            with self.assertRaises(ValueError, msg=str(bad)):
                run(**bad)

    def test_cache(self):
        h = run()
        h["masks"][0]["correlations"][0] = 100
        h["root"]["gap"].clear()
        h["algebra"]["ranks"].clear()
        self.assertEqual(run(), saved("demo"))
        h = saved("polyscan0")
        with self.assertRaises(ValueError):
            polygon.observe(h, {})
        with self.assertRaises(ValueError):
            polygon.observe(h, {"source": {}})

    def test_mutations(self):
        a = saved("demo")
        for k in ("status", "coupling", "masks", "algebra", "response", "geometry", "chi_sign"):
            with self.assertRaises(ValueError):
                polygon.audit(a | {k: None})
        for key in ("gap", "limit", "finite", "floor", "A", "E"):
            x = deepcopy(a)
            del x["root"][key]
            with self.assertRaises(ValueError):
                polygon_lean.certificate(x)
        b = saved("missed")
        b["masks"][0]["mixed_product"][0] = "0"
        with self.assertRaises(ValueError):
            polygon.audit(b)

    def test_metadata(self):
        r = json.loads((ROOT / "reports/workflow/polygon.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        meta = validate(r)
        self.assertEqual(meta, saved("controls"))
        self.assertEqual(
            meta["ten"], {"protected": 123, "broken": 900, "permutation": 43, "product_only": 150}
        )
        self.assertEqual(
            meta["polygons"]["9"]["masks"], {"protected": 8127, "product": 247104, "power": 6912}
        )
        self.assertEqual(meta["checks"], 132)
        svg = figure(r, meta)
        self.assertEqual(svg, (OUT / "protection.svg").read_text())
        ElementTree.fromstring(svg)
        for k in inputs():
            self.assertEqual(lab.encode(r[k]), (OUT / f"{k}.json").read_text())

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            z = saved(k)
            p = polygon_lean.certificate(z)
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("Polygon.prime_moment", p)
            self.assertIn("decide +kernel", p)
            if k in ("demo", "polyflip0", "three", "seven"):
                self.assertIn("apply Polygon.uniform", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                polygon.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(polygon.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertIn("mixed", stream.getvalue())
            self.assertEqual(
                polygon.main(["--resume", str(j), "--read", str(EX / "alone.toml")]), 0
            )
            self.assertIn("protected", stream.getvalue())
