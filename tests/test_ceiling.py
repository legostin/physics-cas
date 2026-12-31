import contextlib
import io
import json
import unittest
from fractions import Fraction as Q
from itertools import product
from random import Random
from xml.etree import ElementTree

from physics_cas import (
    ceiling,
    ceiling_check,
    ceiling_cones,
    ceiling_lean,
    lab,
    workflow,
)
from research.ceiling_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def form(rows, goal="positive", **opts):
    return ceiling.study(
        {
            "mode": "form",
            "axes": list("abcdef")[: len(rows[0]) - 1],
            "terms": rows,
            "goal": goal,
            **opts,
        }
    )


def independent(r):
    names, p, d, s, limits = ceiling.parse(r["input"])
    ceiling_check.verify(r, len(names), p, d, s, limits)


class Search(unittest.TestCase):
    def test_axes(self):
        for rows, answer in (
            ([[1, 1]], "proved"),
            ([[0, 2]], "counterexample"),
            ([[-1, 2]], "counterexample"),
        ):
            z = form(rows)
            self.assertEqual(z["status"], answer)
            independent(z)
        z = form([[5, 3], ["-10/2", 3]], "nonnegative")
        self.assertEqual(z["status"], "proved")
        self.assertEqual(z["form"]["terms"], [])
        ceiling.audit(z)

    def test_omitted_faces(self):
        a = [[1, 3, 1], [1, 0, 4]]
        self.assertEqual(form(a)["point"], [1, 0])
        self.assertEqual(form(a, "nonnegative")["status"], "proved")

    def test_square(self):
        a = [[1, 2, 0], [-2, 1, 1], [1, 0, 2]]
        z = form(a, "nonnegative", order=1)
        self.assertEqual(z["tree"]["ray"], [0, 1, 1, 1])
        self.assertEqual(form(a)["value"], "0")
        self.assertEqual(form(a[:-1] + [["1000000000001/1000000000000", 0, 2]])["status"], "proved")

    def test_deep_witness(self):
        z = ceiling.observe(saved("demo"), {"order": 1, "factor": 97})
        self.assertEqual(z["point"], [2, 0, 1, 0])
        self.assertEqual(z["work"]["nodes"], 2)
        independent(z)

    def test_limited(self):
        for opts in ({"depth": 0}, {"budget": 0}, {"budget": 1}):
            z = ceiling.study(load("demo") | opts)
            self.assertEqual(z["status"], "unresolved")
            self.assertNotIn("tree", z)
            self.assertNotIn("point", z)
            ceiling.audit(z)

    def test_order(self):
        self.assertEqual(saved("demo")["work"]["nodes"], 5)
        self.assertEqual(saved("small")["work"]["nodes"], 7)
        self.assertEqual(saved("small")["form"], saved("demo")["form"])
        self.assertEqual(saved("short")["status"], "unresolved")
        self.assertEqual(ceiling.observe(saved("short"), load("small")), saved("small"))

    def test_substitution(self):
        rand = Random(74113)
        for d in (2, 3, 4, 5):
            terms = {
                m: Q(rand.randint(-5, 5), rand.randint(1, 4))
                for m in product(range(d + 1), repeat=3)
                if sum(m) == d
            }
            for i, j in ((0, 2), (1, 0), (2, 1)):
                lifted = ceiling_cones.substitute(terms, i, j, 5, 3)
                point = tuple(rand.randrange(1, 11) for _ in range(3))
                q = list(point)
                q[i] += 5 * point[j]
                q[j] *= 3
                self.assertEqual(ceiling_cones.value(lifted, point), ceiling_cones.value(terms, q))

    def test_nested_examples(self):
        self.assertEqual(saved("triple")["point"], [1, 1, 1])
        self.assertEqual(saved("pair")["status"], "proved")
        self.assertEqual(saved("zero")["point"], [1, 1, 1])
        self.assertEqual(saved("flat")["status"], "proved")
        self.assertEqual(saved("zero")["value"], "0")

    def test_bad_forms(self):
        for obj in (
            {"axes": ["X", "X"]},
            {"axes": ["x", "y)"]},
            {"terms": [[1, 1, 1], [2, 0, 3]]},
            {"terms": [[1, True, 1]]},
            {"terms": [[True, 1, 1]]},
            {"terms": [[0, 0, 0]]},
            {"terms": [["1/0", 3, 0]]},
            {"terms": [[3, 1, -2]]},
            {"terms": []},
            {"depth": -1},
            {"order": False},
            {"budget": True},
            {"goal": "negative"},
            {"extra": True},
        ):
            with self.subTest(obj=obj), self.assertRaises(ValueError):
                ceiling.study(load("pair") | obj)

    def test_bad_model(self):
        for val in (48, 47, 2.4, False, "96;", "1e3", "97/0", "nan", "1/2", 10001):
            with self.assertRaises(ValueError):
                ceiling.study(load("demo") | {"factor": val})
        with self.assertRaises(ValueError):
            ceiling.observe(saved("demo"), {"mode": "form"})


class Proofs(unittest.TestCase):
    def test_broken_coverage(self):
        for tree in (
            {"leaf": True},
            {"leaf": 1},
            {},
            {"ray": [0, 2, 9, 5], "left": {"leaf": True}},
            saved("small")["tree"]["left"],
        ):
            r = saved("demo")
            r["tree"] = tree
            with self.assertRaises(ValueError):
                independent(r)
            with self.assertRaises(ValueError):
                ceiling_lean.certificate(r)

    def test_ray(self):
        for ray in (
            [0, 2, 0, 1],
            [0, 2, 1, -1],
            [0, 2, 9, True],
            [0, 0, 1, 1],
            [1, 4, 1, 1],
            [0, 2, 1, 1],
        ):
            r = saved("demo")
            r["tree"]["ray"] = ray
            with self.assertRaises(ValueError):
                independent(r)

    def test_false_witness(self):
        for patch in (
            {"value": "0"},
            {"point": [1, 0, 0, 0]},
            {"point": [0] * 4},
            {"point": [-1, 0, 0, 0]},
            {"point": [True, 0, 1, 0]},
            {"point": [4, 0, 2, 0]},
        ):
            with self.assertRaises(ValueError):
                independent(saved("integer") | patch)
        r = saved("zero")
        r["input"]["goal"] = "nonnegative"
        with self.assertRaises(ValueError):
            independent(r)

    def test_tamper(self):
        for key in ("format", "work", "status", "input", "form", "tree", "more"):
            z = saved("demo")
            z[key] = None
            with self.assertRaises(ValueError):
                ceiling.audit(z)
        z = saved("short")
        z["input"]["depth"] = 3
        with self.assertRaises(ValueError):
            ceiling.audit(z)

    def test_boundary(self):
        self.assertEqual(saved("edge")["status"], "proved")
        self.assertEqual(saved("outside")["point"], [13, 0, 7, 0])
        self.assertEqual(saved("outside")["value"], "-1972111491/2117900516")
        self.assertEqual(saved("integer")["value"], "-55576/16807")
        self.assertEqual(
            saved("controls")["binary_quadratics"], {"counterexample": 2208, "proved": 1680}
        )

    def test_lean(self):
        for k in inputs():
            r = saved(k)
            t = ceiling_lean.certificate(r)
            self.assertEqual(t, (EX / (k + ".lean")).read_text())
            self.assertNotIn("sorry", t)
            if k in ("edge", "demo", "small"):
                self.assertIn("Ceiling.fromSign (by norm_num)", t)
                self.assertIn("Ceiling.fromSlice (by norm_num)", t)
            if k == "short":
                self.assertNotIn("theorem sign", t)
                self.assertIn("A single evaluation only", t)
        self.assertEqual(
            ceiling_lean.source(saved("demo"), library=True),
            (ROOT / "PhysicsCAS/CeilingCone.lean").read_text(),
        )

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/ceiling.json").read_text())
        self.assertEqual(ceiling.replay(OUT / "outside.json"), z["results"]["outside"])
        ElementTree.parse(OUT / "limit.svg")

    def test_cli(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(ceiling.main(["--audit", str(OUT / "demo.json")]), 0)
            self.assertEqual(ceiling.main([str(EX / "pair.toml")]), 0)
            self.assertEqual(
                ceiling.main(
                    ["--resume", str(OUT / "demo.json"), "--read", str(EX / "integer.toml")]
                ),
                0,
            )
        self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
        self.assertIn("Знак доказан", out.getvalue())
        self.assertIn("Контрпример для формы", out.getvalue())
