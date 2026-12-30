import io
import json
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, hessian, hessian_lean
from physics_cas.evolve_model import point
from physics_cas.hessian_rank import cancels, classify, separation
from physics_cas.hessian_spectrum import at_point, envelope, periods, split
from physics_cas.polygon_response import mode
from physics_cas.radiative_orbits import candidates
from physics_cas.shield_fourier import Group
from physics_cas.vacuum_series import Box
from research.hessian_audit import first, matter, profiles, val
from research.hessian_checks import PROOFS, validate
from research.hessian_figure import figure
from research.hessian_inputs import EX, FLOW, OUT, PAIR, ROOT, demo, inputs
from research.pendulum_inputs import NAMES

G = Q("6.67430e-11")
L = Q(1, 200)


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def orbit(code):
    return next(candidates(Group(10, 1, 4), 10, 2, code))[1]


class Rank(unittest.TestCase):
    def test_cancellation(self):
        for parts in ([], [(0, 2)], [(0, 2), (0, 8)], [(2, 3), (-1, 12)], [(Q(1, 3), 18), (-1, 2)]):
            self.assertTrue(cancels(parts))
        for parts in ([(1, 2)], [(1, 3), (1, 3)], [(1, 3), (-1, 3 + Q("1e-80"))], [(1, 1), (0, 1)]):
            self.assertFalse(cancels(parts))
        with self.assertRaises(ValueError):
            cancels([(1, 1)] * 3)

    def test_separation(self):
        for values in ((0, 0, 1, 2, 2), (1,) * 10, (0, 5, 0), (Q(1, 7), Q(2, 11))):
            a = separation([sum(Q(x) ** i for x in values) for i in range(1, len(values) + 1)])
            self.assertEqual(a["zero"], values.count(0))
            self.assertEqual(Q(a["floor"]), 1 / sum(1 / Q(x) for x in values if x))
        with self.assertRaises(ValueError):
            separation([0, 0])

    def test_two_pentagons(self):
        a = orbit(PAIR)
        e, f = list(profiles([b.record() for b in a[1:]]))
        self.assertEqual(first(e), 5)
        self.assertEqual(first(f), 5)
        self.assertIsNone(first(e + f))
        z = classify(a, L)
        self.assertTrue(z["protected"])
        self.assertEqual(z["block_first"], [5, 5])
        self.assertEqual(z["block_rank"], 3)
        self.assertEqual(z["rank"], 2)

    def test_changed_coset(self):
        a = orbit(PAIR[:-1] + [-1])
        z = classify(a, L)
        self.assertEqual(z["witness"], {"power": 5, "parts": [["5/32", "2/5"]] * 2})
        self.assertEqual(z["rank"], 3)
        sections = list(profiles([b.record() for b in a[1:]]))
        self.assertEqual(first([v for block in sections for v in block]), 5)

    def test_scope(self):
        a, b, c = orbit(PAIR)
        for blocks in (
            (a,),
            (b, c),
            (a, replace(b, b=0), c),
            (a, b, replace(c, shift=(Q(1, 7), 0))),
        ):
            with self.assertRaises(ValueError):
                classify(blocks, L)
        with self.assertRaises(ValueError):
            classify((a, b, c), L * 2)
        z = classify((a, replace(b, a=b.a / 10**6, b=b.b / 10**6), c), L)
        self.assertFalse(z["isolated"])
        self.assertIsNone(z["rank"])

    def test_full(self):
        for g in ((10, 1, 4), (10, 1, 6), (5, 2, 2), (5, 2, 3)):
            data = [classify(b, L) for _, b in candidates(Group(*g), 10, 2, None)]
            self.assertEqual(Counter(q["block_rank"] for q in data), {2: 22, 3: 42})
            self.assertEqual(Counter(q["rank"] for q in data), {2: 24, 3: 40})
            self.assertEqual(min(Q(q["separation"]["floor"]) for q in data), Q(1, 43850))
            self.assertEqual(
                Counter((q["witness"] or {}).get("power") for q in data),
                {None: 24, 3: 16, 4: 4, 5: 20},
            )


class Spectrum(unittest.TestCase):
    def test_absolute_units(self):
        law = envelope(G, L, Box(Q(5), Q(7)))
        self.assertEqual(mode(5, 5) * (5**4 - 5), Q(775, 192))
        self.assertEqual(Q(law["K"][0]), Q(775, 192))
        a, b = map(Q, law["coefficient"])
        self.assertTrue(Q("1.2008e-10") < a < b < Q("4.6373e-10"))
        self.assertEqual(envelope(2 * G, L, Box(Q(5), Q(7)))["K"], law["K"])

    def test_sign_original_angles(self):
        for d, g in ((-5, [10, 1, 4]), (6, [5, 2, 3])):
            for x in ("1/300", "1/120000000"):
                l = val(x)
                M = matter(g, l, d)[1]
                self.assertGreater(M * d, 0)
                self.assertGreaterEqual(abs(M) / l**10, val("124000/3") - val("1e-23"))

    def test_gap(self):
        law = envelope(G, L, Box(Q(5), Q(7)))
        r = at_point(law, L, Q(8000000), Q(7600))
        self.assertTrue(Q("14.334") < Q(r["fast_days"]) < Q("14.335"))
        self.assertTrue(Q(347434) < Q(r["upper_ev"]) < Q(347435))
        self.assertTrue(r["excluded"])
        t = at_point(law, L / 2, Q(8000000), Q(7600))
        self.assertEqual(Q(t["gap_lower"]) * 256, Q(r["gap_lower"]))
        n = at_point(law, L, Q(0), Q(7600))
        self.assertIsNone(n["fast_days"])
        self.assertFalse(n["excluded"])

    def test_invalid(self):
        for d in (Box(2, 6), Box(6, 8)):
            with self.assertRaises(ValueError):
                envelope(G, L, d)
        self.assertIsNone(periods(Box(-1, 1)))
        self.assertIsNone(periods(point(Q("1e-200"))))

    def test_degenerate_and_unstable(self):
        self.assertEqual(split(point(1), point(1), point(0), point(1))["status"], "open")
        z = split(point(Q(1)), point(Q(2)), point(Q(-1)), point(Q(2)))
        self.assertEqual(z["fast_axis"], 1)
        self.assertEqual(z["status"], "open")
        self.assertIsNone(z["slow_days"])
        self.assertEqual(z["sin2_max"], "1")

    def test_no_cross(self):
        z = split(point(Q(3)), point(Q(2)), Box(0, 3), point(Q(0)))
        self.assertEqual(z["slow"], ["2", "2"])
        self.assertEqual(z["fast"], ["3", "3"])
        self.assertEqual(z["difference"], ["1", "1"])
        self.assertEqual(z["sin2_max"], "0")

    def test_shift(self):
        z = split(Box(Q(4), Q(5)), Box(Q(1), Q(3)), Box(Q(2), Q(4)), Box(-Q(1, 4), 0))
        self.assertEqual(Q(z["change_max"]), Q(1, 32))
        self.assertEqual(Q(z["sin2_max"]), Q(1, 4))
        self.assertEqual(Q(z["slow"][0]), Q(31, 32))

    def test_frozen(self):
        for k in NAMES:
            r = saved("mass" + k)
            self.assertEqual(r["status"], "fixed")
            w = r["window"]
            self.assertEqual(w["status"], "minimum")
            self.assertTrue(Q(0) < Q(w["sin2_max"]) < Q("5.04e-24"))
            self.assertEqual(w["mixed"][1], "0")
            self.assertLess(Q(w["mixed"][0]), 0)
            self.assertGreater(Q(w["direct"][1]), 0)
            self.assertLess(Q(w["change_max"]), Q("6.13e-50"))
            self.assertGreater(Q(w["fast_days"][0]), 63)
            self.assertLess(Q(w["fast_days"][1]), 64)
            self.assertGreater(Q(w["slow_days"][0]), 248000)


class Lifecycle(unittest.TestCase):
    def test_shapes(self):
        for patch in (
            {"symmetry": "unknown"},
            {"period": 0},
            {"period": False},
            {"scale": 0},
            {"scale": 1},
            {"matter_ev": -1},
            {"matter_ev": 10**22},
            {"pick": [True]},
            {"pick": []},
            {"model": "unknown"},
            {"source": {}},
            {"x": 1},
        ):
            with self.assertRaises(ValueError, msg=str(patch)):
                hessian.study(demo() | patch)

    def test_cache(self):
        r = hessian.study(demo())
        r["rows"][0]["block_first"].append(99)
        r["rows"][0]["separation"].clear()
        r["input"]["source"].clear()
        self.assertEqual(hessian.study(demo()), saved("demo"))
        for patch in ({}, {"source": {}}, {"model": "pendulum"}):
            with self.assertRaises(ValueError):
                hessian.observe(r, patch)

    def test_mutations(self):
        a = saved("demo")
        self.assertEqual(hessian.audit(a), a)
        for k in ("example", "counts", "window", "sign", "scheme", "law", "rows"):
            with self.assertRaises(ValueError):
                hessian.audit(a | {k: "altered"})
        for k in ("coefficient", "gamma", "tail", "K"):
            z = deepcopy(a)
            z["law"][k] = "0"
            with self.assertRaises(ValueError):
                hessian_lean.certificate(z)

    def test_split(self):
        a = saved("common")
        self.assertEqual(hessian.observe(a, {"symmetry": "blocks"}), saved("apart"))
        self.assertIsNone(saved("apart")["example"])
        self.assertEqual(hessian.observe(a, {"pick": PAIR[:-1] + [-1]}), saved("opposite"))

    def test_frozen_zero(self):
        z = saved("masssingle")["input"]
        src = z["source"] | {"matter_ev": 0}
        w = hessian.study(z | {"source": src})["window"]
        self.assertEqual(w["sin2_max"], "0")
        self.assertEqual(w["change_max"], "0")

    def test_data(self):
        t = json.loads((ROOT / "reports/workflow/hessian.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        a = validate(t)
        self.assertEqual(a, saved("controls"))
        self.assertEqual(a["total"], 512)
        self.assertEqual(a["sign_checks"], 72)
        self.assertEqual(a["classified"]["together"], 16)
        svg = figure(t, a)
        self.assertEqual(svg, (OUT / "axes.svg").read_text())
        ElementTree.fromstring(svg)

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            r = saved(k)
            s = hessian_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), s)
            self.assertIn("decide +kernel", s)
            self.assertNotIn("sorry", s)
            self.assertNotIn("native_decide", s)
            self.assertEqual("apply HessianLaw.gap" in s, "fixed" in r["counts"])

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as s:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                hessian.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(hessian.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(
                hessian.main(["--resume", str(j), "--read", str(EX / "quiet.toml")]), 0
            )
            self.assertIn("fixed", s.getvalue())
            self.assertIn("False", s.getvalue())
