import contextlib
import io
import json
import unittest
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from unittest.mock import patch
from xml.etree import ElementTree

from physics_cas import flux, isotone, isotone_lean, lab, workflow
from physics_cas import isotone_bounds as b
from physics_cas import isotone_search as search
from physics_cas.vacuum_series import Box
from research.isotone_inputs import EX, FLOW, OUT, ROOT, inputs, load
from research.isotone_reference import cross


def saved(name):
    return json.loads((OUT / (name + ".json")).read_text())


def analyze(rows):
    return isotone.study({"mode": "table", "rows": rows})


def intervals(r):
    return [[Box(*map(Q, v)) for v in row] for row in r["observations"]]


class Selection(unittest.TestCase):
    def test_single_valued(self):
        z = analyze([[1, 2], [1, 6]])
        self.assertEqual(z["status"], "excluded")
        self.assertEqual(z["joint"], ["0", "0"])
        self.assertEqual(z["fixed_inputs"], ["1/2", "1/2"])
        self.assertFalse(z["union"]["attained"])
        self.assertEqual(z["pair_cover"], [0, 1])
        self.assertTrue(all(v["obstruction"]["closed"] for v in z["orientations"].values()))
        self.assertEqual(analyze([[1, 1], [1, 1]])["status"], "compatible")

    def test_touching_inputs(self):
        z = analyze([[[1, 2], 4], [[2, 3], 1]])
        # A decreasing function works away from contact. If both inputs
        # are 2 no single-valued function can give both 4 and 1.
        self.assertEqual(z["status"], "unresolved")
        self.assertEqual(z["joint"], ["0", "0"])
        self.assertFalse(z["orientations"]["-"]["attained"][1])
        self.assertEqual(analyze([[2, 4], [2, 1]])["status"], "excluded")
        self.assertEqual(analyze([[1, 4], [3, 1]])["status"], "compatible")
        self.assertEqual(
            z["orientations"]["+"]["obstruction"], {"pair": [0, 1], "radius": "0", "closed": True}
        )
        self.assertEqual(z["union"]["fit"]["direction"], "-")

    def test_overlapping_boxes(self):
        z = analyze([[[1, 3], 5], [[1, 3], 1]])
        self.assertEqual(z["status"], "unresolved")
        self.assertEqual(z["joint"], ["0", "1/2"])
        self.assertTrue(z["union"]["attained"])
        witness = z["union"]["fit"]["rows"]
        self.assertNotEqual(witness[0][0], witness[1][0])
        self.assertFalse(z["intersection"]["attained"])

    def test_output_contact(self):
        z = analyze([[1, [2, 3]], [1, [3, 4]]])
        self.assertEqual(z["status"], "unresolved")
        self.assertTrue(z["union"]["attained"])
        self.assertEqual([t[-1] for t in z["union"]["fit"]["rows"]], ["3", "3"])
        exact = analyze(load("numbers")["rows"])
        self.assertEqual(exact["joint"], ["1/13"] * 2)
        self.assertTrue(exact["intersection"]["attained"])

    def test_exact_scale_invariance(self):
        rows = load("numbers")["rows"]
        z = analyze(rows)
        y = analyze([[a * 7, b * 13, c * 29] for a, b, c in rows])
        for k in ("joint", "fixed_inputs", "pair_cover", "orientations"):
            self.assertEqual(z[k], y[k])
        self.assertEqual(z["joint"], analyze(rows[::-1])["joint"])

    def test_all_signs(self):
        for d in (2, 3, 4, 5):
            # A single central point and one conflicting corner for every orthant.
            z = analyze([[2] * d + [2]] + [list(v) + [1] for v in product((1, 3), repeat=d)])
            self.assertEqual(z["status"], "excluded")
            self.assertEqual(z["joint"], ["1/5"] * 2)
            self.assertEqual(z["fixed_inputs"], ["1/3"] * 2)
            self.assertFalse(z["union"]["attained"])
            self.assertEqual(len(z["pair_cover"]), 1 + 2**d)
            self.assertEqual(z["minimum_cover"], d < 4)

    def test_strict_box_choices(self):
        # To keep outputs decreasing on this chain while modelling an
        # increasing function, strict order is needed inside the only free column.
        z = [[q, [1, 4], 6 - q] for q in range(1, 6)]
        table = isotone.parse({"mode": "table", "rows": z})
        t = b.realize(table, "++")
        b.verify_fit(table, "++", t)
        self.assertTrue(all(v[1] > w[1] for v, w in combinations(t, 2)))
        t[1][1] = t[0][1]
        with self.assertRaises(ValueError):
            b.verify_fit(table, "++", t)

    def test_permutations(self):
        rng = Random(57)
        for n, d in ((3, 2), (4, 1), (4, 3), (5, 2)):
            for _ in range(10):
                rows = [
                    [[v, v + rng.randrange(3)] for v in rng.choices(range(1, 10), k=d + 1)]
                    for _ in range(n)
                ]
                z = analyze(rows)
                cross(intervals(z), z)

    def test_guaranteed_direction_without_a_common_table(self):
        z = analyze([[[1, 2], [1, 3]], [[4, 6], [4, 6]]])
        self.assertEqual(z["status"], "compatible")
        self.assertEqual(z["joint"], ["0", "0"])
        self.assertEqual(z["intersection"]["infimum"], "1/2")

    def test_positive_and_exact(self):
        for v in (
            0,
            True,
            "-1",
            "0/4",
            "1/0",
            "2e2",
            1.25,
            None,
            [],
            [5, 3],
            {},
            [1, 2, 4],
            "9" * 50,
        ):
            with self.assertRaises(ValueError):
                analyze([[1, 2], [v, 3]])
        for table in (
            [],
            [[1, 2]],
            [[1, 2], [1]],
            [[1, 2], [1, 2, 3]],
            [[1] * 8] * 2,
            [[1] * 7] * 80,
        ):
            with self.assertRaises(ValueError):
                analyze(table)
        z = analyze([["1/2", "0.3"], [1, 2]])
        self.assertEqual(z["observations"][0][1], ["3/10"] * 2)


class Quantization(unittest.TestCase):
    def test_compact_witness(self):
        r = saved("demo")
        t = intervals(r)
        self.assertEqual(r["pair_cover"], [0, 1, 2, 3])
        self.assertTrue(all(b.analyze(s)["status"] == "compatible" for s in combinations(t, 3)))
        pairs = {k: v["obstruction"]["pair"] for k, v in r["orientations"].items()}
        self.assertEqual(pairs, {"++": [0, 1], "+-": [1, 3], "-+": [2, 1], "--": [2, 0]})
        self.assertLess(max(v[1].hi for v in t) - min(v[1].lo for v in t), Q(89, 10**6))
        self.assertEqual(r["joint"], saved("fixed")["joint"])
        self.assertNotEqual(r["observations"], saved("fixed")["observations"])

    def test_sectors(self):
        for key in ("demo", "positive", "pairs", "robust", "wide"):
            z = saved(key)
            for row in z["minima"]:
                self.assertTrue(flux.available(row["raw"]))
                self.assertEqual(flux.project(row["raw"]), tuple(row["flux"]))
                self.assertLess(0, Q(row["proof"]["wall_floor"]))
                self.assertLess(0, Q(row["energy"][0]))
                if key == "positive":
                    self.assertGreater(row["flux"][0], 0)
            if key == "pairs":
                self.assertEqual(z["status"], "compatible")
                self.assertEqual(z["union"]["fit"]["direction"], "-+")
        self.assertGreater(Q(saved("wide")["joint"][0]), Q("0.00332"))

    def test_audit_has_no_search(self):
        with (
            patch.object(search, "grid", side_effect=AssertionError),
            patch.object(search, "center", side_effect=AssertionError),
        ):
            for key in inputs():
                z = saved(key)
                self.assertEqual(isotone.audit(z), z)

    def test_tamper(self):
        for name in ("flux", "center", "raw", "energy"):
            z = saved("demo")
            z["minima"][0][name][0] = 3
            with self.assertRaises((ValueError, ArithmeticError)):
                isotone.audit(z)
        for key in ("union", "intersection"):
            z = saved("numbers")
            z[key]["fit"]["rows"][0][0] = "3/4"
            with self.assertRaises(ValueError):
                isotone.audit(z)
        z = saved("demo")
        z["orientations"]["--"]["obstruction"]["pair"].reverse()
        with self.assertRaises(ValueError):
            isotone.audit(z)

    def test_reject_inputs(self):
        for edits in (
            {"ppm": 0},
            {"ppm": 50000},
            {"positive": 1},
            {"energy": "bad"},
            {"strategy": 0},
            {"g": 2},
        ):
            with self.assertRaises(ValueError):
                isotone.study(load("demo") | edits)
        for v in (
            [[1, 79966], [1, 79966]],
            [[3, 44], [3, 54]],
            [[1, 79966], [True, 79858]],
            [[2, 8], [1, 6]],
        ):
            with self.assertRaises(ValueError):
                isotone.study(load("pairs") | {"sectors": v})
        with self.assertRaises(ValueError):
            isotone.observe(saved("numbers"), {"mode": "scan"})

    def test_certificates(self):
        for key in inputs():
            c = isotone_lean.certificate(saved(key))
            self.assertEqual(c, (EX / (key + ".lean")).read_text())
            self.assertIn("exact IsotoneFit.interpolate", c)
            self.assertIn("#print axioms IsotoneFit.boxes", c)
            self.assertNotIn("sorry", c)
            if key in ("demo", "robust", "wide", "positive", "fixed", "numbers"):
                self.assertIn("exact IsotoneFit.excludeRelative", c)

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/isotone.json").read_text())
        self.assertEqual(isotone.replay(OUT / "demo.json"), z["results"]["demo"])
        self.assertEqual(len(search.grid()), saved("controls")["grid_size"])

    def test_cli(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(isotone.main(["--audit", str(OUT / "demo.json")]), 0)
            self.assertEqual(isotone.main([str(EX / "numbers.toml")]), 0)
        self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
        self.assertIn("исключены", out.getvalue())
        ElementTree.parse(OUT / "directions.svg")
