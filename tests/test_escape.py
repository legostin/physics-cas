import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, escape, escape_lean
from physics_cas.escape_bounds import face
from physics_cas.escape_game import game
from research.escape_checks import PROOFS, validate
from research.escape_figure import figure
from research.escape_inputs import (
    EX,
    FLOW,
    OUT,
    ROOT,
    cap,
    cases,
    exponential,
    flux,
    inputs,
)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class Threshold(unittest.TestCase):
    def test_axis(self):
        t = saved("axis")
        a = Q(t["price"])
        self.assertLess(Q(t["faces"][0]["per_axis"][1]), a)
        self.assertGreater(Q(t["faces"][1]["per_axis"][0]), a)
        self.assertEqual(t["ray"]["direction"], ["-1", "-1", "1", "1"])

    def test_nineteen(self):
        t = saved("nineteen")
        self.assertEqual(t["ray"]["shrinking"], 15)
        self.assertEqual(sum(map(Q, t["ray"]["direction"])), 0)
        self.assertLess(max(Q(f["per_axis"][1]) for f in t["faces"][:14]), Q(t["price"]))
        self.assertLess(Q(t["ray"]["positive"]), Q(t["ray"]["negative_lower"]))

    def test_fixed_exponent(self):
        a = saved("demo")
        b = saved("nineteen")
        self.assertEqual(a["critical"], a["faces"][-2]["per_axis"])
        self.assertLess(Q(a["critical"][1]), Q(a["price"]))
        self.assertNotEqual(Q(a["critical"][0]) * 19, Q(b["cube"][0]))
        self.assertLess(Q(a["price"]), Q(b["critical"][0]))

    def test_refine(self):
        for k, t in [("short", "demo"), ("near", "deep"), ("long", "resolve")]:
            l = saved(k)
            h = saved(t)
            self.assertEqual(l["status"], "open")
            self.assertEqual(h["status"], "minimum")
            a, b = map(Q, l["critical"])
            c, d = map(Q, h["critical"])
            self.assertTrue(a < c <= d < Q(h["price"]) < b)
            self.assertEqual(escape.observe(l, {"cut": h["cut"]}), h)

    def test_minimal_dimension_and_gap(self):
        t = escape.study(cap(2, "5/2", 64, 3))
        self.assertEqual(t["status"], "minimum")
        self.assertNotIn("physical", t)
        a, b = map(Q, t["critical"])
        self.assertLess(a, Q("2.40411"))
        self.assertGreater(b, Q("2.40411"))

    def test_shells(self):
        # Exhaust the actual square including signs and excluding the origin.
        a = sum(
            Q(1, (x * x + y * y) ** 3)
            for x, y in product(range(-4, 5), repeat=2)
            if 0 < x * x + y * y <= 16
        )
        m, rest, v = face(2, 6, 16)
        self.assertLessEqual(m.lo, a)
        self.assertLessEqual(a, m.hi)
        self.assertLessEqual(v.lo * 2, m.lo)
        self.assertLessEqual(m.hi + rest, v.hi * 2)

    def test_zero_and_rate(self):
        z = escape.study(cap() | {"rate": 33, "price": "0"})
        self.assertEqual(z["status"], "escape")
        self.assertEqual(z["ray"]["shrinking"], 1)
        self.assertEqual(saved("weak")["status"], "escape")
        self.assertEqual(saved("strong")["status"], "confined")
        self.assertEqual(saved("weak")["ray"]["positive"], "0")

    def test_catalogue(self):
        t = saved("critical")
        self.assertEqual(t["outcome"], {"minimum": 48, "escape": 16})
        self.assertEqual(sum(q["count"] for q in t["groups"]), 64)
        self.assertEqual(t["groups"][-1]["degrees"], {"4": 44, "6": 4})
        self.assertEqual(t["groups"][0]["degrees"], {"4": 4})
        self.assertEqual(saved("bare")["outcome"], {"escape": 64})
        self.assertEqual(saved("enough")["outcome"], {"minimum": 64})

    def test_parent(self):
        t = json.loads((ROOT / "reports/valley/all.json").read_text())
        delta = inputs()["critical"]
        self.assertEqual(escape.generate(t, delta), saved("critical"))
        t["forms"][0]["well"]["degree"] = 0
        with self.assertRaises(ValueError):
            escape.generate(t, delta)


class Directions(unittest.TestCase):
    def test_tied_game(self):
        v, x, y, _ = game([[-1, -1], [-1, -1]])
        self.assertEqual(v, -1)
        self.assertEqual(sum(x), 1)
        self.assertEqual(sum(y), 1)

    def test_mixed_game(self):
        t = [[Q(-2), Q(1)], [Q(5), Q(-3)]]
        v, x, y, _ = game(t)
        self.assertEqual(x, [Q(4, 11), Q(7, 11)])
        self.assertEqual(y, [Q(8, 11), Q(3, 11)])
        self.assertEqual(v, Q(-1, 11))

    def test_group(self):
        bad, good = saved("group"), saved("linked")
        self.assertEqual(bad["facets"][bad["axis"]]["direction"], ["-1", "-1", "1", "1"])
        self.assertEqual(bad["rate"], "0")
        self.assertEqual(good["rate"], "28/3")
        self.assertEqual(saved("controls")["axis_rates"]["group"], good["rate"])

    def test_unseen_escape(self):
        z = saved("corners")
        self.assertEqual(saved("controls")["axis_rates"]["corners"], "10")
        self.assertEqual(z["rate"], "1269/166")
        self.assertEqual(
            [Q(x) * 166 for x in z["facets"][z["axis"]]["direction"]], [-126, -157, 449, -166]
        )
        self.assertEqual(saved("reweighted")["rate"], "2123/222")
        self.assertEqual(saved("reweighted")["status"], "confined")

    def test_shift_and_permutation(self):
        z = saved("corners")
        s = z["input"]
        rows = [[str(Q(x) + Q(j, 3)) for x in row[::-1]] for j, row in enumerate(s["powers"])]
        r = escape.observe(z, {"powers": rows[::-1]})
        self.assertEqual(r["rate"], z["rate"])
        self.assertEqual(r["axis"], 3 - z["axis"])

    def test_coefficients(self):
        z = saved("balanced")
        self.assertTrue(z["simultaneous"])
        self.assertEqual(z["sufficient"], [z["critical"][1]] * 4)
        self.assertEqual(z["status"], "bounded")
        self.assertEqual(saved("asymmetric")["status"], "open")
        h = saved("insufficient")
        self.assertEqual(h["status"], "escape")
        self.assertEqual(h["ray"]["direction"], ["-1", "1/3", "1/3", "1/3"])

    def test_weak_dual(self):
        z = escape.study(exponential([[6, 0], [0, 9]], 25))
        self.assertEqual(z["status"], "bounded")
        self.assertFalse(z["simultaneous"])
        self.assertTrue(all(Q(t) == 2 * Q(z["critical"][1]) for t in z["sufficient"]))

    def test_subsets(self):
        n = 5
        for k in range(1, n):
            rows = [[2 * int(i in w) for i in range(n)] for w in combinations(range(n), k)]
            z = escape.study(exponential(rows, 1))
            self.assertEqual(z["rate"], escape.study(flux(n, k))["rate"])

    def test_flux(self):
        self.assertEqual(saved("family")["powers"], comb(100, 50))
        self.assertEqual(saved("family")["rate"], "100/99")
        self.assertEqual(saved("highest")["rate"], "2/19")
        self.assertEqual(saved("twoform")["critical_power"], "76/3")
        self.assertEqual(saved("boundary")["status"], "open")
        self.assertEqual(saved("raised")["status"], "confined")


class Lifecycle(unittest.TestCase):
    def test_cases(self):
        for k, (s, expected) in cases().items():
            with self.subTest(k=k):
                t = escape.study(s)
                self.assertEqual(t["status"], expected)
                self.assertEqual(t, saved(k))

    def test_invalid_inputs(self):
        s = cases()["group"][0]
        for z in (
            None,
            {},
            {"mode": 1},
            cap(1),
            cap(65),
            cap(p=20),
            cap(p=85),
            cap(cut=19),
            cap(cut=513),
            cap(price=1.0),
            cap(price="-1"),
            cap() | {"rate": 0},
            flux(5, 5),
            flux(2, True),
            flux(9, 7, 0),
            flux(6, 0),
            flux(129, 1),
            s | {"prices": [0] * 4},
            s | {"powers": []},
            s | {"powers": [[5], [1, 2]]},
            exponential([[2**40, 1]], 1),
            exponential([[0] * 25], 1),
            exponential([[0, 1]] * 65, 1),
        ):
            with self.subTest(z=z), self.assertRaises(ValueError):
                escape.study(z)

    def test_inputs_not_aliases(self):
        z = cases()["group"][0]
        t = escape.study(z)
        z["powers"][0][0] = 999
        self.assertEqual(t, saved("group"))
        for delta in ({}, {"mode": "powers"}, {"source": {}}, {"strength": "1"}):
            with self.assertRaises(ValueError):
                escape.observe(t, delta)

    def test_forged(self):
        for k, key in (
            ("demo", "critical"),
            ("critical", "outcome"),
            ("group", "rate"),
            ("axis", "ray"),
            ("deep", "status"),
        ):
            z = saved(k)
            z[key] = 0
            with self.assertRaises(ValueError):
                escape_lean.certificate(z)
        z = saved("corners")
        z["facets"][0]["mix"][0] = "3"
        with self.assertRaises(ValueError):
            escape.audit(z)

    def test_independent(self):
        w = json.loads((ROOT / "reports/workflow/escape.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        controls = validate(w)
        self.assertEqual(saved("controls"), controls)
        self.assertEqual(controls["families"], 21)
        self.assertEqual(controls["mean_tests"], 132)
        svg = figure(w, controls)
        self.assertEqual(svg, (OUT / "escape.svg").read_text())
        ElementTree.fromstring(svg)

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            r = saved(k)
            p = escape_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), p)
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("#print axioms Rectangular.stable", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                escape.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(escape.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(escape.main(["--resume", str(j), "--read", str(EX / "short.toml")]), 0)
            self.assertIn("minimum", stream.getvalue())
            self.assertIn("open", stream.getvalue())
