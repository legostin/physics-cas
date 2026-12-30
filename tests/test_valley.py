import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, valley, valley_lean
from physics_cas.valley_lattice import ball, count
from physics_cas.valley_well import evaluate, split
from research.valley_checks import PROOFS, validate
from research.valley_figure import figure
from research.valley_inputs import (
    EX,
    FLOW,
    OUT,
    ROOT,
    A,
    B,
    C,
    D,
    S,
    cases,
    inputs,
    orbit,
    request,
)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def model(k):
    return saved(k)["forms"][0]


class Lattice(unittest.TestCase):
    def test_ball(self):
        for q, d in product(range(5), range(1, 8)):
            t = list(ball(q, d))
            self.assertEqual(len(set(t)), count(q, d))
            self.assertTrue(all(len(x) == q and sum(map(abs, x)) <= d for x in t))

    def test_split(self):
        for w in ball(5, 8):
            u, v, h = split(w)
            self.assertEqual(tuple(a - b for a, b in zip(u, v, strict=True)), w)
            self.assertTrue(all(abs(t) <= 1 for t in h))
            d = sum(map(abs, w))
            self.assertEqual(sum(map(abs, u)), (d + 1) // 2)
            self.assertEqual(sum(map(abs, v)), d // 2)

    def test_no_relations(self):
        d = saved("free")
        self.assertEqual(d["classification"]["locks"], [])
        self.assertEqual(d["classification"]["degree"], 4)
        self.assertEqual(d["well"]["massive"], 2)

    def test_cover(self):
        a, b = (saved(k)["classification"] for k in ("cover", "even"))
        self.assertEqual(a["source_diagonal"], [2])
        self.assertIsNone(a["local_degree"])
        self.assertEqual(b["degree"], 8)
        self.assertEqual(b["locks"], [[6, -1]])

    def test_nonunit_minor(self):
        d = saved("denom")
        self.assertEqual(d["classification"]["chart"]["denominator"], 6)
        self.assertEqual(d["classification"]["degree"], 8)
        self.assertEqual(d["well"]["spectrum"]["normal"], ["7/57", "251/120"])

    def test_index(self):
        a, b = (saved(k) for k in ("index", "gap"))
        c = a["classification"]
        self.assertEqual(c["local_degree"], 4)
        self.assertEqual(c["steps"][-1]["diagonal"], [1, 1, 1, 2])
        self.assertEqual(len(c["relations"]), 4)
        self.assertEqual(b["classification"]["degree"], 6)
        self.assertEqual(b["classification"]["local_degree"], 4)
        self.assertEqual(a["well"]["massive"], b["well"]["massive"])
        self.assertEqual(a["probe"]["total"], "0")
        self.assertEqual(b["probe"]["total"], "2/5")

    def test_large(self):
        c = saved("edge")["classification"]
        self.assertEqual(c["steps"][-1]["flat"], 1)
        self.assertEqual(saved("long")["classification"]["degree"], 16)
        self.assertEqual(saved("shallow")["status"], "flat")
        with self.assertRaises(ValueError):
            valley.study(orbit([[1]] * 9, [1] * 9, 16, [1]))

    def test_negative_and_repeated(self):
        c = saved("signed")
        self.assertEqual(c["probe"]["total"], "0")
        self.assertEqual(c["well"]["zero"], 1)
        self.assertEqual(c["classification"]["steps"][0]["phase"], "single")
        self.assertEqual(c["classification"]["degree"], 4)

    def test_change_of_basis(self):
        d = saved("demo")
        other = [[x, 2 * x + y] for x, y in d["input"]["waves"]]
        q = valley.observe(d, {"waves": other, "direction": [4, -1]})
        self.assertEqual(q["classification"]["relations"], d["classification"]["relations"])
        self.assertEqual(q["well"]["curve"], d["well"]["curve"])

    def test_bad(self):
        s = cases()["demo"][0]
        for a in (
            {"waves": [[1, 1]] * 4},
            {"waves": [[1, 1]]},
            {"waves": [[1, 0], [0, 1], [0, 0], [1, 1]]},
            {"direction": [1, True]},
            {"direction": [0, 0]},
            {"degree": 3},
            {"degree": 15},
            {"degree": 18},
            {"radii_sq": [0] * 4},
            {"probe": [1, 2]},
            {"degree": True},
            {"radii_sq": [1, 2, 3, -1]},
            {"direction": [1, 2.0]},
            {"mode": "x"},
            {"unknown": 9},
        ):
            with self.assertRaises(ValueError):
                valley.study(s | a)


class Mass(unittest.TestCase):
    def test_total(self):
        self.assertEqual(saved("test")["probe"]["total"], "0")
        z = saved("off")["probe"]
        self.assertEqual(Q(z["total"]), Q(z["pairs"]) + Q(z["radial"]))
        self.assertGreater(Q(z["pairs"]), 0)
        self.assertGreater(Q(z["radial"]), 0)

    def test_curvature(self):
        for key in ("demo", "free", "signed", "long", "denom", "gap", "even", "off"):
            z = saved(key)["well"]
            b = z["curve"]
            self.assertTrue(Q(b["leading"]) >= Q(b["floor"]) > 0)
            self.assertEqual(z["dimension"], z["zero"] + z["massive"])
        c = model("single")["well"]["curve"]
        self.assertEqual(c["leading"], "1/160000")
        self.assertEqual(Q(c["leading"]), 10000 * Q(model("slow")["well"]["curve"]["leading"]))

    def test_profiles(self):
        for v, n, z, d in zip(
            [S, A, B, C, D], [20, 20, 20, 19, 19], [6, 6, 6, 5, 5], [4, 4, 4, 6, 6], strict=True
        ):
            name = next(k for k, p in inputs().items() if p.get("pick") == v)
            r = saved(name)
            self.assertEqual(r["samples"][0]["swaps"]["extra_floor"], z)
            w = model(name)["well"]
            self.assertEqual(w["dimension"], n - 1)
            self.assertEqual(w["degree"], d)
            self.assertEqual(w["massive"], n - 3)
            self.assertEqual(w["metric"], [["1/40000", "0"], ["0", "1/40000"]])
            level = w["spectrum"]["eigenvalues"]
            self.assertEqual(sum(a["count"] for a in level), n - 3)
            self.assertTrue(all(1 <= Q(y["value"]) <= 2 for y in level))

    def test_complement(self):
        w = model("square")["well"]
        z = [(Q(1), Q(0))] * 4
        y = [0] * w["complement"]
        self.assertEqual(evaluate(w, z, y)["total"], "0")
        y[1] = 3
        self.assertEqual(evaluate(w, z, y)["total"], "9/2")
        with self.assertRaises(ValueError):
            evaluate(w, z, [])

    def test_partial(self):
        q = valley.observe(saved("all"), {"degree": 4})
        self.assertEqual(q["counts"], {"4": 48, "open": 16})
        self.assertEqual(q["outcome"], {"built": 48, "flat": 16})
        self.assertEqual(q["status"], "partial")
        self.assertEqual(model("blind")["well"]["zero"], 3)
        self.assertEqual(model("blindtwo")["well"]["zero"], 4)

    def test_symmetries(self):
        r = saved("all")
        self.assertEqual(len(r["forms"]), 11)
        self.assertEqual(len(r["samples"]), 64)
        self.assertEqual(
            [t["signs"] for t in r["symmetry"]["tests"] if t["missing"] is None], [[1, 1], [-1, -1]]
        )
        for z in r["samples"]:
            a = z["actions"]["inversion"]
            self.assertTrue(all(a[j] == i for i, j in enumerate(a)))
            self.assertEqual(sum(i < j for i, j in enumerate(a)), z["swaps"]["kernel_floor"])

    def test_labels(self):
        self.assertEqual(model("duala"), model("dualb"))
        self.assertNotEqual(saved("duala")["samples"], saved("dualb")["samples"])
        self.assertNotEqual(model("dualb"), model("small"))
        self.assertEqual(model("dualb")["classification"], model("small")["classification"])


class Lifecycle(unittest.TestCase):
    def test_mutations(self):
        for k, y in (
            ("index", "classification"),
            ("free", "well"),
            ("off", "probe"),
            ("all", "forms"),
            ("square", "symmetry"),
            ("double", "samples"),
        ):
            z = saved(k)
            self.assertEqual(valley.audit(z), z)
            z[y].clear()
            with self.assertRaises(ValueError):
                valley_lean.certificate(z)
            self.assertEqual(valley.audit(saved(k)), saved(k))

    def test_parent(self):
        p = json.loads((ROOT / "reports/twins/demo.json").read_text())
        self.assertEqual(valley.generate(p, request(A)), saved("duala"))
        p["catalogue"]["samples"].pop()
        with self.assertRaises(ValueError):
            valley.generate(p, request(A))

    def test_validation(self):
        d = saved("square")
        for s in (
            {"scale": 1},
            {"extra": 3},
            {"winding": 0},
            {"pick": [True] + C[1:]},
            {"pick": [7] * 8},
            {"mode": "orbit"},
            {},
            {"scale": 0},
            {"direction": [1]},
        ):
            with self.assertRaises(ValueError):
                valley.observe(d, s)
        self.assertEqual(valley.observe(saved("index"), {"degree": 6}), saved("gap"))

    def test_independent(self):
        w = json.loads((ROOT / "reports/workflow/valley.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        controls = validate(w)
        self.assertEqual(saved("controls"), controls)
        self.assertEqual(controls["lines"], 991)
        self.assertEqual(controls["primitive_vectors"], 28389)
        svg = figure(w, controls)
        self.assertEqual(svg, (OUT / "valley.svg").read_text())
        ElementTree.fromstring(svg)

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            r = saved(k)
            p = valley_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), p)
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("#print axioms ValleyLaw.parity", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                valley.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(valley.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(valley.main(["--resume", str(j), "--read", str(EX / "off.toml")]), 0)
            self.assertIn("built", stream.getvalue())
            self.assertIn("массивных", stream.getvalue())
