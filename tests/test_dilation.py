"""Scale discovery, a physical gauge bound and its numerical application."""

import contextlib
import io
import json
import unittest
from fractions import Fraction as Q
from itertools import permutations, product
from unittest.mock import patch

from physics_cas import dilation as d
from physics_cas import dilation_lean, flux, lab, workflow
from physics_cas import dilation_search as s
from research.dilation_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class Lines(unittest.TestCase):
    def test_reference(self):
        r = d.study(load("demo"))
        self.assertEqual(r["candidates"], 7)
        self.assertEqual([t["direction"] for t in r["lines"]], [[0, 1, 0], [0, 1, -2], [1, 0, 0]])
        x = r["lines"][1]
        self.assertEqual(x["ratio_floor"], "3/8")
        self.assertEqual(x["energy_coefficient"], "143")
        self.assertEqual(x["residues"], ["0"] * 7 + ["3", "8", "48", "280/9"])
        self.assertEqual(x["roots"], ["-13", "-11"])
        self.assertEqual(x["powers"][-4:], ["-10", "-9", "-19", "-53/3"])

    def test_rejections(self):
        for k in ("demo", "simple", "bulk", "wall", "both", "inside"):
            r = saved(k)
            n = len(r["basis"]) - 1
            seen = [tuple(row["rhs"]) for key in ("rejected", "lines") for row in r[key]]
            self.assertCountEqual(seen, list(product((0, 1), repeat=n))[1:])
            for w in r["rejected"]:
                self.assertNotIn(Q(w["value"]), (0, 1))
            self.assertEqual(d.audit(r), r)

    def test_large_direction_and_rational_input(self):
        # Integer directions of size 1009 are necessary for two of these lines.
        t = load("demo") | {
            "nuisance": [[0, 1], [1, 1], [0, "1010/1009"]],
            "negative": [2, 1],
            "positive": [3, 1],
            "probes": [],
        }
        expected = {(1, 0), (0, 1), (1, 1009)}
        for order in permutations(t["nuisance"]):
            r = d.study(t | {"nuisance": [*order, order[1]]})
            self.assertEqual({tuple(w["direction"]) for w in r["lines"]}, expected)
            for w in r["lines"]:
                self.assertEqual(len(set(w["powers"][:4])), 2)

    def test_unchanged_by_linear_coordinates(self):
        def transform(v):
            x, y, z = map(Q, v)
            return list(map(str, [x + y, z - x, x + z]))

        t = load("demo")
        r = d.study(
            {
                key: transform(v)
                if key in ("negative", "positive")
                else [transform(u) for u in v]
                if key in ("nuisance", "probes")
                else v
                for key, v in t.items()
            }
        )
        self.assertEqual([w["ratio_floor"] for w in r["lines"]], [None, "3/8", None])

    def test_wrong_sign(self):
        t = load("simple") | {"nuisance": [[-2], [2]]}
        self.assertEqual(d.study(t)["status"], "unresolved")
        self.assertEqual(
            d.study(load("simple"))["lines"][0]["residues"], ["0", "0", "2", "6", "-1/4", "0", "6"]
        )
        self.assertFalse(d.study(load("simple") | load("inside"))["lines"])

    def test_bad(self):
        for data in (
            {"negative": [0]},
            {"nuisance": [[0, 0, 0], [1, 2, 3]]},
            {"nuisance": None},
            {"positive": [False, 1, 0]},
            {"probes": [["x", 0, 0]]},
            {"mode": "bogus"},
            {"positive": ["1/0", 0, 0]},
            {"nuisance": [[0], [1.0]]},
            {"extra": False},
        ):
            with self.assertRaises(ValueError):
                d.study(load("demo") | data)
        for data in (
            {"raw": [1, 4, -4, -4, 2]},
            {"raw": [0, 0, 0, 0, 4]},
            {"seed": [1, 2]},
            {"seed": [0] * 7},
        ):
            with self.assertRaises(ValueError):
                d.study(load("origin") | data)

    def test_tamper(self):
        for key in ("powers", "direction", "residues", "roots", "rhs"):
            z = saved("demo")
            z["lines"][1][key][0] = "1"
            with self.assertRaises(ValueError):
                d.audit(z)
        r = saved("demo")
        with self.assertRaises(ValueError):
            d.audit(r | {"rejected": []})
        with self.assertRaises(ValueError):
            d.observe(r, {"mode": "minimum"})

    def test_other_identity(self):
        for k in ("demo", "simple"):
            z = saved(k)
            for row in z["lines"]:
                i = len(z["input"]["nuisance"]) + 2
                p = list(map(Q, row["powers"][:i]))
                weights = list(map(Q, row["residues"][:i]))
                b, c = map(Q, row["roots"])
                for x in (list(range(2, 2 + i)), [(-1) ** j * j for j in range(i)]):
                    grad = s.dot(p, x)
                    second = s.dot([r * r for r in p], x)
                    self.assertEqual(second - (b + c) * grad + b * c * sum(x), s.dot(weights, x))


class Minimum(unittest.TestCase):
    def test_sector(self):
        z = saved("small")
        r = z["row"]
        self.assertEqual(r["flux"], [-101, 1, 64466])
        self.assertEqual(flux.lift(*r["flux"], *r["fiber"]), tuple(r["raw"]))
        v = flux.energy(r)
        self.assertLess(Q("0.00614497676587"), v.lo)
        self.assertLess(v.hi, Q("0.00614497676590"))
        self.assertTrue(Q(0) < Q(r["ppm"][0]) < Q("0.07"))
        self.assertLess(267 * v.hi, flux.energy(saved("middle")["row"]).lo)

    def test_quantities(self):
        for k in ("origin", "middle", "small"):
            r = saved(k)
            x = r["observables"]
            a, b, z = [d.extract(x, name) for name in ("gauge_squared", "planck_squared", "Z")]
            w = a * b * d.TWO_PI
            self.assertGreaterEqual(min(w.hi, z.hi), max(w.lo, z.lo))
            self.assertGreater(d.extract(x, "ratio").lo, Q("0.999"))
            self.assertLess(d.extract(x, "curvature").hi, Q(1, 2))
            self.assertLess(a.hi, Q(1, 10**13))
            self.assertGreater(a.lo, Q(8, 10**14))

    def test_isolation_without_seeker(self):
        with patch.object(d, "locate", side_effect=AssertionError):
            z = saved("small")
            self.assertEqual(d.audit(z), z)
            z["observables"]["ratio"][0] = "1"
            with self.assertRaises(ValueError):
                d.audit(z)
            for bad in (None, {}, {"center": []}, {"center": z["row"]["center"][:-1]}):
                with self.assertRaises(ValueError):
                    d.audit(z | {"row": bad})

    def test_observe(self):
        for k in ("middle", "small"):
            self.assertEqual(d.observe(saved("origin"), load(k)), saved(k))

    def test_lean(self):
        for k in inputs():
            r = saved(k)
            proof = dilation_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), proof)
            self.assertIn("#print axioms Dilation.strip", proof)
            self.assertNotIn("sorry", proof)
            if r["status"] == "separated":
                self.assertIn("apply Dilation.floorRatio", proof)
            elif r["status"] == "minimum":
                self.assertIn("GramFloor.integer", proof)

    def test_flow(self):
        r = workflow.run(FLOW)
        self.assertEqual(lab.encode(r), (ROOT / "reports/workflow/dilation.json").read_text())
        for k in inputs():
            self.assertEqual(d.replay(OUT / f"{k}.json"), r["results"][k])

    def test_cli(self):
        for k in ("demo", "both", "small"):
            with contextlib.redirect_stdout(io.StringIO()) as s1:
                d.main(["--audit", str(OUT / f"{k}.json")])
            self.assertIn("CERTIFICATES_CHECKED", s1.getvalue())
            with contextlib.redirect_stdout(io.StringIO()) as s2:
                d.summary(saved(k))
            self.assertIn({"demo": "3/8", "both": "не получена", "small": "g₄²"}[k], s2.getvalue())
