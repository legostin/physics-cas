import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, escape, facet, facet_lean
from physics_cas.facet_seed import jacobian, solve
from physics_cas.facet_series import UNIT, coefficients, grid_root, series
from physics_cas.facet_windows import slice_value
from research.facet_checks import PROOFS, validate
from research.facet_figure import figure
from research.facet_inputs import (
    DEMO,
    EX,
    FLOW,
    OUT,
    ROOT,
    anchor,
    cases,
    family,
    inputs,
    search,
)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def contains(bounds, v):
    return Q(bounds[0]) <= v <= Q(bounds[1])


class Geometry(unittest.TestCase):
    def test_counterexample(self):
        a = saved("simple")
        self.assertTrue(a["hidden"])
        self.assertEqual(a["path"]["squares"], ["1", "2", "2", "1/4"])
        self.assertEqual(a["path"]["velocity"], ["-1", "-1", "-1", "3"])
        self.assertEqual(prod(map(Q, a["path"]["squares"])), 1)
        self.assertEqual(sum(map(Q, a["path"]["velocity"])), 0)
        self.assertTrue(all(Q(t["cost"]) > Q(t["cube"][1]) for t in a["rays"]))
        excess = 2 + Q(4, 16) + Q(8, 81) - Q("2.02") - Q(5, 16)
        self.assertEqual(excess, Q(527, 32400))
        self.assertLess(Q(a["path"]["leading"][1]), -excess)

    def test_optimized_anchor(self):
        a, b = saved("demo"), saved("simple")
        self.assertGreater(Q(a["face"]["ratio"][0]), Q(b["face"]["ratio"][1]))
        self.assertTrue(Q(a["straight"][1]) < 1 < Q(a["critical"][0]))
        self.assertTrue(a["hidden"])
        self.assertEqual(saved("blind")["status"], "open")

    def test_two_crossings(self):
        t = saved("window")
        u = t["crossings"]
        negative, positive = u["lower"], u["upper"]
        self.assertEqual((u["cheap"], u["dear"]), (1, 2))
        self.assertTrue(Q("1.06219") < Q(negative[0]["q"]) < Q(negative[1]["q"]) < Q("1.06220"))
        self.assertTrue(Q("4.2863") < Q(positive[0]["q"]) < Q(positive[1]["q"]) < Q("4.2869"))
        for l, r in (negative, positive[::-1]):
            self.assertLess(Q(r["energy"][1]), 0)
            self.assertGreater(Q(l["energy"][0]), 0)

    def test_decisions(self):
        self.assertEqual(saved("plus3")["status"], "escape")
        self.assertEqual(saved("plus4")["status"], "confined")
        self.assertEqual(saved("close")["status"], "open")
        self.assertEqual(saved("deeper")["status"], "escape")
        self.assertEqual(saved("other")["status"], "confined")
        self.assertEqual(saved("deeper")["critical"], saved("other")["critical"])
        self.assertTrue(contains(saved("close")["critical"], Q("1.03592")))

    def test_drop_largest(self):
        for k in ("huge", "shuffle"):
            a, b = saved(k), saved("demo")
            self.assertEqual(a["critical"], b["critical"])
            self.assertEqual(a["straight"], b["straight"])
        a = saved("shuffle")
        self.assertEqual(a["removed"], 0)
        self.assertEqual(a["path"]["velocity"], ["3", "-1", "-1", "-1"])
        self.assertEqual(a["path"]["squares"][2], "1")

    def test_nonseparation(self):
        for key in ["same", "pair"]:
            row = saved(key)
            self.assertEqual(row["gap"], "equal")
            self.assertEqual(row["status"], "none")
            self.assertIsNone(row["separator"])
        row = saved("tiny")
        self.assertEqual(row["gap"], "strict")
        self.assertEqual(row["status"], "open")
        self.assertIsNone(row["separator"])

    def test_bound_at_endpoint(self):
        t = saved("demo")
        r = facet.observe(t, {"scale": t["critical"][1]})
        self.assertEqual(r["status"], "bounded")

    def test_reproduce_equal_prices(self):
        for new, old, form in (("twenty", "demo", "confined"), ("nineteen", "nineteen", "escape")):
            r = saved(new)
            t = json.loads((ROOT / f"reports/escape/{old}.json").read_text())
            self.assertEqual(r["status"], form)
            expected = [Q(u) / Q("2.01") for u in t["critical"]]
            self.assertEqual(list(map(Q, r["straight"])), expected)
            # The direct face evaluation rounds after division and may tighten the bracket.
            lo, hi = map(Q, r["critical"])
            self.assertEqual(lo, max(expected[0], Q(r["face"]["ratio"][0])))
            self.assertLessEqual(lo, hi)
            self.assertLessEqual(hi, expected[1])
        self.assertEqual(len(saved("nineteen")["path"]["first"]), 15)

    def test_ray_gives_escape(self):
        r = saved("through")
        self.assertFalse(r["hidden"])
        self.assertEqual(r["radial"], "escape")
        self.assertEqual(r["path"]["form"], "through")
        self.assertEqual(r["path"]["squares"], ["1"] * 4)

    def test_control_series(self):
        data = saved("controls")["series"]
        self.assertEqual([t["n"] for t in data], list(range(3, 25)))
        for item in data:
            q = Q(item["scale"])
            self.assertTrue(Q(item["straight"][1]) < q < Q(item["critical"][0]))
            self.assertGreater(Q(item["observed"]), q)
        self.assertTrue(facet.study(family(9))["hidden"])


class Sums(unittest.TestCase):
    def test_integer_counts(self):
        for shape in ((1, 3), (2, 5, 6), (1, 2, 3, 5)):
            cut = 17
            counts = {}
            for v in product(*(range(-isqrt(cut // a), isqrt(cut // a) + 1) for a in shape)):
                m = sum(x * x * a for x, a in zip(v, shape, strict=True))
                if m <= cut:
                    counts[m] = counts.get(m, 0) + 1
            self.assertEqual(coefficients(shape, cut), counts)

    def test_shares(self):
        for shape in ((1, 2, 2), (3, 6, 7), (7, 11, 13)):
            t = series(shape, 8, 16)
            leading = Q(0)
            w = [Q(0)] * 3
            for v in product(range(-4, 5), repeat=3):
                terms = [x * x * a for x, a in zip(v, shape, strict=True)]
                m = sum(terms)
                if not 0 < m <= 16 * min(shape):
                    continue
                f = Q(min(shape), m) ** 4
                leading += f
                for i, z in enumerate(terms):
                    w[i] += f * z / m
            self.assertTrue(contains(t["head"], leading))
            self.assertEqual(sum(w), leading)
            for z, x in zip(t["axes"], w, strict=True):
                self.assertTrue(contains(z["share"], x))

    def test_relative_scaling(self):
        t = facet.study(anchor([3, 6, 6]))
        self.assertEqual(t["face"], saved("simple")["face"])

    def test_sparse_slice(self):
        x = slice_value(1, 3, 8, 64, Q(9, 8))
        self.assertEqual(x.record(), series((8, 9, 9), 8, 64)["value"])

    def test_square_roots(self):
        for k, p in product([1, 17, 23, 98], [3, 4, 7, 12, 86]):
            l, h = grid_root(1, k, p)
            self.assertTrue(l * l * k**p <= UNIT**2 <= h * h * k**p)
            self.assertLessEqual(h - l, 1)

    def test_alternate_tail(self):
        a = saved("narrow")
        b = saved("uniformtail")
        self.assertEqual(a["status"], "open")
        self.assertEqual(b["status"], "confined")
        self.assertTrue(Q(b["face"]["uniform"]) < 1 < Q(b["face"]["weighted"]))

    def test_newton_matrix(self):
        b = [0.0, 0.1, 0.45]
        groups = [2, 1, 1]
        _, j = jacobian(b, groups, 9)
        for k in range(3):
            m = b.copy()
            m[k] += 1e-5
            r = jacobian(m, groups, 9)[0]
            m[k] -= 2e-5
            l = jacobian(m, groups, 9)[0]
            for i in range(3):
                self.assertAlmostEqual(j[i][k], (r[i] - l[i]) / 2e-5, 7)
        self.assertIsNone(solve([[0, 0]]))


class Lifecycle(unittest.TestCase):
    def test_examples(self):
        for k, (s, status) in cases().items():
            with self.subTest(k=k):
                r = facet.study(s)
                self.assertEqual(r["status"], status)
                self.assertEqual(r, saved(k))

    def test_parent(self):
        p = json.loads((ROOT / "reports/escape/asymmetric.json").read_text())
        self.assertEqual(p["status"], "open")
        self.assertEqual(facet.generate(p, inputs()["resolve"]), saved("resolve"))
        self.assertEqual(saved("resolve")["status"], "confined")
        self.assertTrue(saved("invent")["hidden"])
        p["status"] = "confined"
        with self.assertRaises(ValueError):
            facet.generate(p, inputs()["resolve"])

    def test_transfer(self):
        s = saved("resolve")["input"]["source"]
        s["powers"] = [[7 + y for y in t] for t in s["powers"]]
        s["powers"].append([8, 0, 0, 0])
        s["prices"][0] = "1.2"
        s["prices"].append(1)
        p = escape.study(s)
        r = facet.generate(p, inputs()["resolve"])
        self.assertEqual(r["critical"], saved("resolve")["critical"])
        for key in ("corners", "demo"):
            with self.assertRaises(ValueError):
                facet.generate(
                    json.loads((ROOT / f"reports/escape/{key}.json").read_text()),
                    inputs()["resolve"],
                )

    def test_bad_input(self):
        for z in [
            None,
            {},
            search([]),
            search([1]),
            search([0, 3]),
            search([-1, 1]),
            search([1.0, 1]),
            search([1] * 25),
            search(scale=0),
            search(grid=True),
            search(cut=513),
            search(p=4),
            anchor([0, 1, 1]),
            anchor([1]),
            anchor([1, True, 2]),
            search() | {"depth": 0},
            search([1, 2, 3, 4]) | {"depth": 8},
            search() | {"mode": "other"},
            search() | {"source": {}},
            search(grid=10**10),
        ]:
            with self.subTest(z=z), self.assertRaises(ValueError):
                facet.study(z)
        for delta in ({}, {"source": {}}, {"mode": "search"}, {"cut": 3}):
            with self.assertRaises(ValueError):
                facet.observe(saved("demo"), delta)

    def test_mutated(self):
        for key in ("separator", "gap", "critical", "path", "radial", "removed", "order"):
            r = saved("demo")
            r[key] = None
            with self.assertRaises(ValueError):
                facet.audit(r)
        r = saved("window")
        r["crossings"]["lower"][0]["q"] = "1"
        with self.assertRaises(ValueError):
            facet_lean.certificate(r)
        r = facet.study(search())
        r["face"]["axes"][0]["x"] = ["0", "0"]
        self.assertEqual(facet.study(search()), saved("demo"))
        self.assertEqual(DEMO, saved("demo")["input"]["prices"])

    def test_short_scale(self):
        for l, h, answer in (("0.9", "1.1", 1), ("1.01", "1.05", "1.02"), ("1.1", "1.2", "1.11")):
            self.assertEqual(facet.decimal_between(Q(l), Q(h)), Q(answer))

    def test_independent(self):
        w = json.loads((ROOT / "reports/workflow/facet.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        controls = validate(w)
        self.assertEqual(saved("controls"), controls)
        self.assertEqual(len(controls["series"]), 22)
        self.assertEqual(controls["quadrature"], [88, 116])
        svg = figure(w, controls)
        self.assertEqual(svg, (OUT / "facet.svg").read_text())
        ElementTree.fromstring(svg)

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            r = saved(k)
            p = facet_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), p)
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("#print axioms Separation.separate", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                facet.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(facet.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(facet.main(["--resume", str(j), "--read", str(EX / "plus4.toml")]), 0)
            self.assertIn("escape", stream.getvalue())
            self.assertIn("confined", stream.getvalue())
