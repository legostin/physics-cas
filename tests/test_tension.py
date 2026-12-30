import io
import json
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, lab, tension, tension_lean
from physics_cas.evolve_model import point
from physics_cas.shield_fourier import Group
from physics_cas.tension_ewald import bounds, coefficient, continued, decay, integrals
from physics_cas.tension_rank import floor_rank, floor_sign, pair, search, weight
from physics_cas.tension_waves import character, count, modes, partitions, trace
from physics_cas.tension_waves import tension as local
from research.tension_audit import ctx, real
from research.tension_checks import PROOFS, validate
from research.tension_figure import figure
from research.tension_inputs import EX, FLOW, OUT, ROOT, demo, inputs

G = Group(10, 1, 4)
TOP = Q(1, 40000)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def run(**kw):
    return tension.study(demo() | kw)


class Heat(unittest.TestCase):
    def test_decay(self):
        for n in [0, 1, 8, 32, 48, 96]:
            z = decay(n)
            e = ctx.exp(-ctx.pi * n)
            self.assertTrue(real(z.lo) <= e <= real(z.hi))

    def test_incomplete_gamma(self):
        for v, m in product([Q(-2), Q(0), Q(5), Q("6.5")], [1, 3, 18, 71]):
            x = ctx.pi * m
            for j, a in enumerate(integrals(v, m, 12, 96)):
                b = real(v + j)
                w = ctx.gammainc(b, x, ctx.inf) / x**b
                self.assertTrue(real(a.lo) <= w <= real(a.hi), (v, m, j))

    def test_nesting(self):
        for a in [Q("0.5"), Q(1), Q(3)]:
            z = point(Q("3.14"))
            old = continued(a, z, 0)
            self.assertEqual(old.record(), ["0", "1"])
            for i in range(1, 40):
                u = continued(a, z, i)
                self.assertTrue(old.lo <= u.lo <= u.hi <= old.hi)
                old = u

    def test_zero_mass_circle(self):
        # In one dimension the power sums p_j reduce to r^j.
        v = -3 * ctx.zeta(5) / (64 * ctx.pi**6)
        for k in range(1, 7):
            a = point(Q(0))
            for p in partitions(k):
                a += coefficient(1, 48, 96, p)
            w = v * (-4) ** k / factorial(k)
            self.assertTrue(real(a.lo) - ctx.mpf("1e-27") < w < real(a.hi) + ctx.mpf("1e-27"))

    def test_tail(self):
        for d in (1, 6, 9, 16):
            a, b, c = [bounds(d, j) for j in (24, 48, 96)]
            self.assertTrue(a[0] == b[0] == c[0] and 0 < c[1] < b[1] < a[1])
        for d, k in [(1, 1), (0, 48), (17, 30), (6, 97)]:
            with self.assertRaises(ValueError):
                bounds(d, k)


class Orbit(unittest.TestCase):
    def test_walks(self):
        for k in range(1, 6):
            w = Counter(
                (sum(x), sum(y))
                for steps in product([(1, 0), (-1, 0), (0, 1), (0, -1)], repeat=k)
                for x, y in [zip(*steps, strict=True)]
            )
            self.assertEqual(w, {t: count(k, *t) for t in w})
            self.assertEqual(w, trace(G, (0,), k))

    def test_clipped(self):
        self.assertEqual(list(modes(G, 3)), [])
        z = run(limit=1, order=1)
        self.assertEqual(z["status"], "open")
        self.assertEqual(z["rows"], [])
        self.assertIn("Generated.constraints", tension_lean.certificate(z))

    def test_characters(self):
        r = saved("demo")
        for s in r["sectors"]:
            mask = tuple(s["mask"])
            self.assertEqual(len(mask), s["dimension"])
            self.assertEqual(character(G, mask, 1, 0), s["sign"])
            self.assertEqual(character(G, mask, 0, 1), -s["sign"])
            self.assertEqual(character(G, mask, 2, 2), len(mask))
        with self.assertRaises(ValueError):
            character(G, (1,), 1, 0)

    def test_local_sign(self):
        for w in modes(G, 10):
            p = sum(map(abs, w))
            a = local(w, 1, 12, TOP)
            b = local(w, -1, 12, TOP)
            self.assertEqual(a[0][0].lo, (-1) ** abs(w[1]))
            self.assertEqual(a[1], 0)
            self.assertEqual(a[-1].scale((-1) ** p), b[-1])
            self.assertEqual(
                a[0][0].lo * factorial(p), (-1) ** abs(w[1]) * count(p, *w) * weight(w)
            )

    def test_relabel(self):
        a, b = (saved(k) for k in ("maskflip0", "maskflip1"))
        self.assertEqual([z["shapes"] for z in a["rows"]], [z["shapes"] for z in b["rows"]])
        self.assertEqual(
            a["search"]["witness"]["lower"], saved("demo")["search"]["witness"]["lower"]
        )

    def test_same_local(self):
        a, b = saved("demo")["rows"][:2]
        self.assertIsNone(pair(a, b, [-1, 1], TOP))
        self.assertEqual(pair(a, b, [1], TOP)["signs"], [1, -1])
        self.assertEqual(pair(a, b, [-1], TOP)["signs"], [1, 1])
        self.assertIsNone(pair(a | {"ratio": None}, b, [1], TOP))

    def test_rank(self):
        t = saved("demo")
        w = t["search"]["witness"]
        a, b = w["rows"]
        self.assertIsNone(floor_rank([a, a], TOP))
        self.assertEqual(floor_rank([a, b], TOP), w)
        self.assertEqual(floor_rank([b, a], TOP)["lower"], w["lower"])
        self.assertEqual(floor_sign(b), saved("same")["search"]["witness"])
        self.assertIsNone(floor_sign(b | {"delta": [["-1", "1"]]}))

    def test_all_corners(self):
        z = saved("demo")
        w = z["search"]["witness"]
        P = w["order"]
        a, b = w["rows"]
        s, t = [Q(r["cost"]) * (TOP / 4) ** (P - r["order"]) for r in (a, b)]
        for x, y, u, v in product(*[list(map(Q, c)) for c in a["delta"] + b["delta"]]):
            det = x * v - y * u
            self.assertTrue(Q(w["det"][0]) <= det <= Q(w["det"][1]) < 0)
            self.assertGreaterEqual(
                abs(det), Q(w["lower"]) * max(abs(v) * s + abs(y) * t, abs(u) * s + abs(x) * t)
            )

    def test_minimality(self):
        r = saved("earlytest")
        for i in range(4, 11):
            rows = [t for t in r["rows"] if t["degree"] <= i]
            for kind, k in (("signed", 8), ("same", 7)):
                v = search(rows, r["tensions"], TOP, kind)
                self.assertEqual(v["witness"] is not None, i >= k)

    def test_shrinking(self):
        for u, v in zip(saved("demo")["rows"], saved("tiny")["rows"], strict=True):
            for (a, b), (c, d) in zip(u["ratio"], v["ratio"], strict=True):
                self.assertTrue(Q(a) <= Q(c) <= Q(d) <= Q(b))

    def test_empty(self):
        self.assertIsNone(search([], [-1, 1], TOP, "signed")["witness"])
        self.assertIsNone(search(saved("fourth")["rows"], [1], TOP, "signed")["witness"])


class Lifecycle(unittest.TestCase):
    def test_invalid(self):
        for bad in [
            {"limit": 0},
            {"depth": 400},
            {"depth": False},
            {"cut": 23},
            {"order": 4},
            {"order": 15},
            {"scheme": [11, 2, 1]},
            {"scheme": [5, 1, 1]},
            {"scale": "-1/500"},
            {"scale": 0},
            {"scale": "1/199"},
            {"scale": True},
            {"local": "free"},
            {"wraps": "sectors"},
            {"wraps": None},
            {"orientation": "reverse"},
            {"source": {}},
            {"new_field": True},
        ]:
            with self.assertRaises(ValueError, msg=str(bad)):
                run(**bad)

    def test_parent(self):
        src = saved("maskflip0")["input"]["source"]
        with self.assertRaises(ValueError):
            tension.study(saved("maskflip0")["input"] | {"source": src | {"include": False}})
        for f in tension.observe, tension.generate:
            with self.assertRaises(ValueError):
                f(saved("demo"), {"source": src})
            with self.assertRaises(ValueError):
                f({}, {})

    def test_cache(self):
        z = run()
        z["spaces"][4]["basis"][0][1] = "-1"
        z["rows"][0]["shapes"][0]["series"].clear()
        self.assertEqual(run(), saved("demo"))

    def test_mutations(self):
        z = saved("demo")
        for k in ("status", "sectors", "spaces", "format", "tensions", "search", "rows"):
            with self.assertRaises(ValueError):
                tension.audit(z | {k: None})
        for k in ("lower", "det", "order", "rows"):
            u = deepcopy(z)
            del u["search"]["witness"][k]
            with self.assertRaises(ValueError):
                tension_lean.certificate(u)
        for k in ("series", "value", "analytic", "lattice"):
            u = deepcopy(z)
            del u["rows"][1]["shapes"][0][k]
            with self.assertRaises(ValueError):
                tension.audit(u)

    def test_reports(self):
        r = json.loads((ROOT / "reports/workflow/tension.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        meta = validate(r)
        self.assertEqual(meta, saved("controls"))
        self.assertEqual(meta["sampled_span_rows"], 204)
        svg = figure(r, meta)
        self.assertEqual(svg, (OUT / "residue.svg").read_text())
        ElementTree.fromstring(svg)
        for k in inputs():
            self.assertEqual(lab.encode(r[k]), (OUT / f"{k}.json").read_text())

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            z = saved(k)
            p = tension_lean.certificate(z)
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("Tension.seventh", p)
            self.assertIn("decide +kernel", p)
            w = z["search"]["witness"]
            if w:
                self.assertIn("Tension.Independent" if w["det"] else "Tension.Aligned", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "demo.json"
            p = Path(d) / "demo.lean"
            self.assertEqual(
                tension.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(tension.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertIn("separated", stream.getvalue())
            self.assertEqual(
                tension.main(["--resume", str(j), "--read", str(EX / "seven.toml")]), 0
            )
            self.assertIn("open", stream.getvalue())
