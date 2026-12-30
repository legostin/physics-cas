import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, twins, twins_lean
from physics_cas.radiative_orbits import candidates
from physics_cas.shield_fourier import Group
from physics_cas.twins_motion import angle, close, power
from physics_cas.twins_orbits import match, radical, signature
from physics_cas.twins_sign import odd_factor, partitions, quotient
from physics_cas.vacuum_series import Box
from research.twins_checks import PROOFS, validate
from research.twins_figure import figure
from research.twins_inputs import EX, FLOW, OUT, ROOT, demo, inputs, other


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class Search(unittest.TestCase):
    def test_radical(self):
        for q in [Q(1), Q(1, 5), Q(5, 36), Q(41, 48), Q(9, 10)]:
            r, c = radical(q)
            self.assertEqual(c * c * r, q)
        self.assertEqual(radical(Q(3, 8)), (6, Q(1, 4)))
        self.assertEqual(radical(Q(16, 25)), (1, Q(4, 5)))

    def test_all(self):
        for g in [(10, 1, 4), (10, 1, 6), (5, 2, 2), (5, 2, 3)]:
            z = match(Group(*g), 10, 2)
            self.assertEqual(z["classes"], 62)
            self.assertEqual(len(z["twins"]), 2)
            self.assertEqual(z["mismatch"], {"0": 848, "2": 848, "3": 174, "4": 82, "5": 62})
            for t in z["twins"]:
                p, q = (z["samples"][i]["rings"] for i in t["pair"])
                self.assertEqual((p["sine"], q["sine"]), (-1, 1))
                self.assertEqual(p["axis"], q["axis"])
                self.assertEqual(p["cosine"], q["cosine"])
                self.assertEqual(sorted(p["order"][0] + p["order"][1]), list(range(10)))

    def test_duals(self):
        g = Group(10, 1, 4)
        a, b = saved("late")["motion"]["ids"]

        def sig(code):
            return signature(next(candidates(g, 10, 2, code))[1][1:])

        self.assertEqual(sig(a), sig(b))
        self.assertNotEqual(sig(a), sig(b[:-1] + [1]))

    def test_distinct(self):
        for k, n in (("fewer", 16), ("slow", 4)):
            z = saved(k)
            self.assertEqual(z["status"], "unique")
            self.assertEqual(z["catalogue"]["classes"], n)
        z = twins.study(demo() | {"extra": 5, "winding": 1})
        self.assertEqual(z["status"], "empty")


class Projection(unittest.TestCase):
    def test_partitions(self):
        for i, n in enumerate((1, 1, 2, 3, 5, 7, 11)):
            s = list(partitions(i))
            self.assertEqual(len(set(s)), n)
            self.assertTrue(all(sum(v) == i and list(v) == sorted(v) for v in s))

    def test_coefficients(self):
        self.assertEqual(odd_factor(5, 5), Q(5, 8))
        self.assertEqual(odd_factor(5, 7), Q(35, 32))
        self.assertEqual(odd_factor(3, 3), Q(-3, 2))
        for m, j in [(3, 2), (3, 6), (4, 5), (5, 12)]:
            with self.assertRaises(ValueError):
                odd_factor(m, j)

    def test_weighted_filter(self):
        for b in range(1, 28):
            for m in range(3, 16, 2):
                w = sum(comb(b, i) for i in range(b + 1) if abs(2 * i - b) >= m)
                for z in [Q(1), Q(5, 2), Q(32)]:
                    self.assertLessEqual(z**m * w, 2 * (z + 1 / z) ** b)

    def test_monotone(self):
        for m in (3, 5, 7, 9):
            d = Q("0.00224")
            a = quotient(20, m, d, 192, min(4, m - 1), extreme=False)
            b = quotient(20, m, d, 192, min(4, m - 1))
            self.assertEqual(a["layers"], b["layers"])
            self.assertLessEqual(Q(b["error"]), Q(a["error"]))
            self.assertLessEqual(Q(b["rate"]), Q(a["rate"]))
            for k in ("near", "far", "varying"):
                z = b[k]
                self.assertLessEqual(4 * d * Q(z["growth"]), Q(z["radius"]))

    def test_open(self):
        for k in ("large", "loose", "unfiltered"):
            q = saved(k)["law"]
            a, b = map(Q, q["value"])
            self.assertLess(a, 0)
            self.assertGreater(b, 0)
            self.assertEqual(q["sign"], 0)
        a = saved("eleven")["law"]
        b = saved("unfiltered")["law"]
        self.assertEqual(a["layers"], b["layers"])
        self.assertLess(Q(a["value"][1]), -22000)
        self.assertGreater(Q(a["value"][0]), -23000)

    def test_positive_margin(self):
        r = saved("demo")
        a, b = map(Q, r["law"]["value"])
        self.assertTrue(Q("1148.75") < a < b < Q("1149.26"))
        self.assertLess(Q(r["law"]["slope"]), Q("0.31"))


class Motion(unittest.TestCase):
    def test_control(self):
        z = Box(-Q(1, 2), Q(1, 3))
        self.assertEqual(power(z, 2), Box(0, Q(1, 4)))
        self.assertEqual(power(z, 3), Box(-Q(1, 8), Q(1, 27)))
        c, s = angle(Box(-Q(1, 7), Q(1, 7)))
        self.assertLessEqual(c.lo, 1)
        self.assertGreaterEqual(c.hi, 1)
        self.assertLess(s.lo, 0)
        self.assertGreater(s.hi, 0)

    def test_closure(self):
        c = close(*map(Q, (1, 1, 0, 0, 0, 2, 3)))
        self.assertEqual(c["fields"], ["2", "3"])
        self.assertEqual(close(*map(Q, (1, 1, 1, 0, 1, 2, 3)))["status"], "open")
        self.assertEqual(close(*map(Q, (1, 1, 0, 1, 0, 2, 3)))["status"], "open")
        z = close(Q(2), Q(1), Q(0), Q(1, 2), Q(0), Q(1), Q(1))
        self.assertEqual(list(map(Q, z["fields"])), [6, 4])
        with self.assertRaises(ValueError):
            close(1, 1, 0, -1, 0, 2, 3)

    def test_horizon(self):
        full = saved("late")["motion"]
        short = saved("short")["motion"]
        self.assertEqual(full["initial"], short["initial"])
        self.assertGreater(Q(full["det"]), Q("0.91"))
        self.assertLess(Q(full["signal_max"]), Q("3.28e-11"))
        self.assertLess(Q(short["signal_max"]), Q("5e-13"))
        self.assertEqual(full, saved("reverse")["motion"])

    def test_acceleration(self):
        for k, lo, hi in (("late", "1.02e-19", "1.05e-19"), ("early", "-3.21e-16", "-3.11e-16")):
            a, b = map(Q, saved(k)["motion"]["initial"]["signal"])
            self.assertTrue(Q(lo) < a < b < Q(hi))

    def test_pair(self):
        q = saved("late")
        a, b = q["motion"]["ids"]
        self.assertEqual(q["input"]["source"]["pick"], a)
        self.assertEqual(saved("reverse")["input"]["source"]["pick"], b)
        self.assertEqual(saved("alone")["motion"], {"status": "open", "by": "partner"})

    def test_common_root(self):
        s = saved("late")["input"]
        a = s["source"]
        z = twins.study(s | {"source": a | {"matter_ev": 0}})
        self.assertEqual(z["motion"]["initial"], saved("late")["motion"]["initial"])
        for days in ("0", 3601):
            with self.assertRaises(ValueError):
                twins.study(s | {"days": days})


class Lifecycle(unittest.TestCase):
    def test_input(self):
        for patch in (
            {"scale": 0},
            {"scheme": [4, 2, 2]},
            {"extra": 4},
            {"extra": 13},
            {"scale": "1/100"},
            {"winding": False},
            {"x": 1},
            {"depth": 5},
            {"cut": 19},
            {"cut": None},
        ):
            with self.assertRaises(ValueError):
                twins.study(demo() | patch)
        for patch in (
            {"sides": 2},
            {"dimension": 3},
            {"depth": 5},
            {"sides": 4},
            {"extreme": 1},
            {"delta": 0},
            {"delta": 1},
            {"dimension": 36},
        ):
            with self.assertRaises(ValueError):
                twins.study(other(5) | patch)

    def test_mutations(self):
        a = saved("demo")
        self.assertEqual(twins.audit(a), a)
        for k in ("far", "layers", "value", "slope", "delta"):
            z = deepcopy(a)
            z["law"][k] = None
            with self.assertRaises(ValueError):
                twins_lean.certificate(z)
        a["catalogue"]["samples"][0]["id"].clear()
        with self.assertRaises(ValueError):
            twins.audit(a)
        self.assertEqual(twins.study(demo()), saved("demo"))

    def test_replay(self):
        self.assertEqual(twins.observe(saved("eleven"), {"extreme": False}), saved("unfiltered"))
        for edit in ({}, {"source": {}}):
            with self.assertRaises(ValueError):
                twins.observe(saved("demo"), edit)

    def test_independent(self):
        w = json.loads((ROOT / "reports/workflow/twins.json").read_text())["results"]
        self.assertTrue(FLOW.exists())
        controls = validate(w)
        self.assertEqual(saved("controls"), controls)
        self.assertEqual(controls["comparisons"]["demo"], 2016)
        self.assertEqual(len(controls["quotients"]), 7)
        svg = figure(w, controls)
        self.assertEqual(svg, (OUT / "twins.svg").read_text())
        ElementTree.fromstring(svg)

    def test_certificates(self):
        self.assertEqual(set(PROOFS), set(inputs()))
        for k in PROOFS:
            r = saved(k)
            p = twins_lean.certificate(r)
            self.assertEqual((EX / f"{k}.lean").read_text(), p)
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            if r.get("catalogue_status") == "resolved":
                self.assertIn("exact TwinLaw.witness", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j, p = Path(d) / "demo.json", Path(d) / "demo.lean"
            self.assertEqual(
                twins.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertEqual(twins.main(["--audit", str(j)]), 0)
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(twins.main(["--resume", str(j), "--read", str(EX / "loose.toml")]), 0)
            self.assertIn("resolved", stream.getvalue())
            self.assertIn("open", stream.getvalue())
