import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, factorial
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, deform, deform_lean
from physics_cas.deform_bounds import coefficient, leading, low, part, short, theorem
from physics_cas.deform_precision import precision, unit_root
from physics_cas.deform_search import compare, measure, overlaps, recover
from physics_cas.radiative import interval
from research.deform_checks import PROOFS, validate
from research.deform_figure import figure
from research.deform_inputs import (
    EX,
    FLOW,
    OUT,
    ROOT,
    A,
    B,
    C,
    D,
    cases,
    inputs,
    parity,
    signal,
)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class Bounds(unittest.TestCase):
    def test_first_shell(self):
        for n in range(2, 25):
            for m in range(1, n + 1):
                self.assertEqual(part(n, m, 1, 1), 1)
                self.assertEqual(leading(n, m) * factorial(m), 2 * (-(n + 4)) ** m)

    def test_small(self):
        z = theorem()
        self.assertEqual(len(z["finite"]), 23)
        self.assertEqual(sum(len(r["head"]) for r in z["finite"]), 105)
        self.assertEqual(max((Q(r["error"]), r["n"]) for r in z["finite"]), (Q("0.922012"), 16))
        self.assertLess(Q(z["next"]), Q(1, 2))
        self.assertLess(Q(short(24)["error"]), Q(1, 2))
        self.assertEqual(low(3, 3)[0], Q(-25, 224))
        for n in (1, 25):
            with self.assertRaises(ValueError):
                short(n)

    def test_global_scale(self):
        for n in (1, 2, 25, 128):
            self.assertEqual(coefficient(n, 1)["response"], [str(Q(-4, n))] * 2)

    def test_circle(self):
        for n, m in [
            (2, 2),
            (3, 3),
            (5, 4),
            (8, 7),
            (15, 15),
            (16, 16),
            (25, 18),
            (89, 87),
            (128, 128),
        ]:
            c = coefficient(n, m)
            x = interval(c["ratio"])
            self.assertTrue(Q(1, 16) <= x.lo <= x.hi <= Q(31, 16))
            self.assertTrue(interval(c["response"]).scale((-1) ** m).lo > 0)
        for n, m in [(0, 1), (1, 2), (129, 2), (4, 0), (4, True)]:
            with self.assertRaises(ValueError):
                coefficient(n, m)

    def test_twins(self):
        src = json.loads((ROOT / "reports/twins/unfiltered.json").read_text())
        self.assertEqual(src["law"]["sign"], 0)
        target = deform.generate(src, {"mode": "coefficient"})
        self.assertEqual(target, saved("local"))
        self.assertEqual(target["odd_ring"]["sign"], -1)
        self.assertTrue(
            overlaps(interval(target["odd_ring"]["value"]), interval(src["law"]["value"]))
        )
        with self.assertRaises(ValueError):
            deform.generate(src, {"mode": "theorem"})

    def test_odd(self):
        for m in range(3, 22, 2):
            c = deform.study({"mode": "coefficient", "dimension": 23, "order": m})
            self.assertEqual(c["odd_ring"]["sign"], (-1) ** ((m - 1) // 2))


class Comparison(unittest.TestCase):
    def test_equal_moments(self):
        for a, b, k, d in ((A, B, 5, -25200), (C, D, 6, 86400)):
            for j in range(1, k + 1):
                self.assertEqual(sum(x**j for x in a) - sum(x**j for x in b), d if j == k else 0)
        for name, q in (("demo", 9), ("six", 8)):
            r = saved(name)
            self.assertEqual(r["axis"], ["1"])
            self.assertEqual(r["squared"][:-1], ["0"] * (r["degree"] - 1))
            self.assertEqual(Q(r["difference"]) ** 2, Q(r["squared"][-1]))
            self.assertEqual(r["denominator"], q)

    def test_hidden_interaction(self):
        for d in range(2, 8):
            s = parity(d)
            a = deform.study(s)
            self.assertEqual(a["degree"], d)
            self.assertEqual(a["axis"], ["1"] * d)
            self.assertEqual(a["difference"], str(2**d * factorial(d)))
            self.assertEqual(Q(a["squared"][-1]), 4**d * factorial(d))
            self.assertEqual(deform.study(s | {"through": d - 1})["status"], "unresolved")

    def test_rational_and_zero(self):
        a = [["2/3", 0], [0, 0], ["2/3", 0], [0, 0]]
        b = [[0, 0], [0, 0], ["1/3", 0], [1, 0]]
        c = compare(a, b, 4)
        self.assertEqual(c["degree"], 2)
        self.assertEqual(c["difference"], str(Q(-2, 9)))
        self.assertEqual(compare(a, list(reversed(a)), 4)["status"], "permutation")
        self.assertEqual(compare([[0]], [[1]], 1)["axis"], ["1"])

    def test_bad_comparisons(self):
        for a, b, m in (
            ([], [], 1),
            ([[0]], [[1], [-1]], 1),
            ([[0, 1]], [[0]], 1),
            ([[0]], [[0]], 2),
            ([[True]], [[0]], 1),
            ([[0]], [[0]], False),
            ([[2**25]], [[0]], 1),
            ([["1/4194304"]], [[0]], 1),
        ):
            with self.assertRaises(ValueError):
                compare(a, b, m)


class Inverse(unittest.TestCase):
    def test_round_trip(self):
        for name, target, n, q, count in (
            ("measure5", A, 5, 9, 33649),
            ("measure6", C, 6, 8, 74613),
        ):
            z = deform.generate(saved(name), inputs()["order" + str(n)])
            self.assertEqual(z["status"], "identified")
            self.assertEqual(z["sample"][0]["values"], target)
            self.assertNotIn("values", z["input"])
            self.assertEqual(comb(2 * q + n, n), count)
            self.assertEqual(z["total"], count)

    def test_ambiguity(self):
        r = saved("order4")
        self.assertEqual([t["values"] for t in r["sample"]], [A, B])
        self.assertEqual(r["sample"][0]["predicted"], r["sample"][1]["predicted"])
        self.assertEqual(saved("coarse")["count"], 5)
        self.assertEqual(saved("coarse")["inside"], 3)
        self.assertEqual(saved("shallow")["count"], 1)
        self.assertEqual(saved("shallow")["status"], "open")
        self.assertEqual(saved("wrong")["status"], "excluded")

    def test_small_grids(self):
        for n, q in ((1, 1), (2, 2), (3, 2), (4, 2)):
            for v in combinations_with_replacement(range(-q, q + 1), n):
                r = measure(list(v), q, 192, n)
                z = recover(n, q, r["ratios"], 192, show=64)
                self.assertGreaterEqual(z["inside"], 1)
                self.assertTrue(any(c["values"] == list(v) and c["inside"] for c in z["sample"]))

    def test_trace(self):
        r = saved("volume")
        self.assertEqual(r["ratios"][0], ["-8/15"] * 2)
        for n in range(1, 6):
            c = measure([1] * n, 1, 192, n)
            for k, b in enumerate(c["ratios"], 1):
                v = Q((-4) ** k, factorial(k))
                self.assertTrue(Q(b[0]) <= v <= Q(b[1]))

    def test_grid_checks(self):
        for patch in (
            {"cut": True},
            {"cut": 1},
            {"cut": 193},
            {"through": 6},
            {"values": [-10]},
            {"values": [True]},
            {"grid": 0},
            {"values": []},
        ):
            with self.assertRaises(ValueError):
                deform.study(signal(A, 9) | patch)
        a = saved("order5")["input"]
        for patch in (
            {"show": 0},
            {"show": 65},
            {"grid": True},
            {"grid": 32},
            {"dimension": 11},
            {"ratios": [[1, -1]]},
            {"ratios": []},
            {"ratios": [0]},
            {"values": A},
        ):
            with self.assertRaises(ValueError):
                deform.study(a | patch)

    def test_export(self):
        p = saved("measure5")
        for patch in ({"through": 6}, {"resolution": 0}, {"cut": 1}, {"values": A}):
            with self.assertRaises(ValueError):
                deform.generate(p, inputs()["order5"] | patch)
        with self.assertRaises(ValueError):
            deform.generate(saved("order5"), inputs()["order5"])


class Precision(unittest.TestCase):
    def test_root(self):
        for n in (2, 3, 5, 10):
            for x in (Q(9), Q(1), Q(3, 13), Q(1, 10**120)):
                a, b = unit_root(x, n)
                self.assertTrue(0 < a <= b <= 1)
                self.assertLessEqual(a**n, min(x, 1))
                self.assertGreaterEqual(b**n, min(x, 1))
                self.assertLess(b / a - 1, Q(1, 10**18))

    def test_exponent(self):
        for n in range(2, 8):
            a, b = [precision(n, 1, str(Q(1, 10**p))) for p in (18, 18 + n)]
            for k in ("upper", "lower"):
                self.assertLess(abs(Q(a[k]) / Q(b[k]) - 10), Q(1, 10**18))
        self.assertEqual(saved("large")["upper"], "2")

    def test_slope(self):
        g = precision(3, 1, "1/100")
        self.assertTrue(all(Q(row["tail"]) == Q(row["finite"]) == 0 for row in g["orders"]))
        self.assertEqual(precision(6, 2, "1/10000")["factor"], 144)
        for p in ((1, 1, 1), (2, 0, 1), (3, 1, 0), (2, 1, 2), (11, 1, 1)):
            with self.assertRaises(ValueError):
                precision(*p)


class Lifecycle(unittest.TestCase):
    def test_mutations(self):
        for name, key in (
            ("order5", "history"),
            ("resolution", "orders"),
            ("demo", "coefficient"),
            ("local", "odd_ring"),
            ("table", "finite"),
            ("measure6", "mass"),
        ):
            z = deepcopy(saved(name))
            self.assertEqual(deform.audit(z), z)
            z[key].clear()
            with self.assertRaises(ValueError):
                deform_lean.certificate(z)
            self.assertEqual(deform.audit(saved(name)), saved(name))

    def test_observation(self):
        self.assertEqual(deform.observe(saved("mixed"), {"through": 3}), saved("blind"))
        for fields in ({}, {"mode": "compare"}, {"cut": 128}):
            with self.assertRaises(ValueError):
                deform.observe(saved("mixed"), fields)
        for field in ({"mode": "theorem", "n": 4}, {"mode": "other"}, {}, None):
            with self.assertRaises(ValueError):
                deform.study(field)
        self.assertEqual(deform.study(cases()["demo"][0]), saved("demo"))

    def test_independent(self):
        w = json.loads((ROOT / "reports/workflow/deform.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        controls = validate(w)
        self.assertEqual(saved("controls"), controls)
        self.assertEqual(controls["short_terms"], 210)
        self.assertEqual(len(controls["primitive"]), 6)
        svg = figure(w, controls)
        self.assertEqual(svg, (OUT / "deform.svg").read_text())
        ElementTree.fromstring(svg)

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            r = saved(k)
            p = deform_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), p)
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("#print axioms SortedMoments.stability", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                deform.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(deform.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(
                deform.main(["--resume", str(j), "--read", str(EX / "exchange.toml")]), 0
            )
            self.assertIn("distinct", stream.getvalue())
            self.assertIn("permutation", stream.getvalue())
