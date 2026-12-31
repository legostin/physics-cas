"""Uniform inverse problems, branch independence and the flux lattice."""

import contextlib
import io
import json
import unittest
from fractions import Fraction as Q
from unittest.mock import patch
from xml.etree import ElementTree

from physics_cas import (
    dilation,
    flux,
    lab,
    matching,
    matching_bounds,
    matching_lean,
    matching_search,
    workflow,
)
from physics_cas import flux_bounds as fb
from physics_cas import isolate_system as ss
from physics_cas.vacuum_series import Box
from research.matching_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def point(x):
    return Box(Q(x), Q(x))


class Isolation(unittest.TestCase):
    def test_ill_scaled(self):
        den = 10**18
        r = ss.enclose(
            [point(Q(1, den**2))], [[point(Q(1, den))]], 0, Q(1, 10**10), entries=[(0, 0)]
        )
        self.assertEqual(Q(r["inverse_bound"]), den)
        self.assertEqual(Q(r["radius"]), Q(2, den))
        self.assertEqual(Q(r["contraction"]), 0)
        x, y = map(Q, r["responses"][0]["entry"])
        self.assertLessEqual(x, den)
        self.assertGreaterEqual(y, den)

    def test_response(self):
        # Enclose the solution of w²=2 in the local coordinate w-1.4.
        # The derivative wrt the right hand side must contain 1/(2 sqrt(2)).
        r = ss.enclose([point(Q(-1, 25))], [[point(Q(14, 5))]], 2, Q(1, 10), entries=[(0, 0)])
        self.assertLess(Q(r["contraction"]), Q(1, 20))
        rad = Q(r["radius"])
        self.assertLess((Q(7, 5) - rad) ** 2, 2)
        self.assertGreater((Q(7, 5) + rad) ** 2, 2)
        a, b = map(Q, r["responses"][0]["entry"])
        self.assertLess(a * a * 8, 1)
        self.assertGreater(b * b * 8, 1)

    def test_uniform(self):
        # All RHS in a small interval, not only the midpoint.
        r = ss.enclose(
            [Box(-1, 2), point(0)],
            [[point(0), point(4)], [point(1), point(3)]],
            0,
            10,
            entries=[(0, 0), (1, 0)],
        )
        self.assertGreaterEqual(Q(r["radius"]), 2)
        for t, v in zip(r["responses"], [Q(-3, 4), Q(1, 4)], strict=True):
            l, h = map(Q, t["entry"])
            self.assertLessEqual(l, v)
            self.assertGreaterEqual(h, v)

    def test_error_budget(self):
        e = Box(Q("0.995"), Q("1.005"))
        r = ss.enclose([point(0)], [[e]], 1, 1, entries=[(0, 0)])
        lo, hi = map(Q, r["responses"][0]["entry"])
        self.assertLessEqual(lo, 1 / e.hi)
        self.assertGreaterEqual(hi, 1 / e.lo)
        self.assertGreater(Q(r["radius"]), 0)
        self.assertEqual(Q(r["derivative_error"]), Q(5, 1000))

    def test_rejects(self):
        for args in (
            ([], [], 1, 1),
            ([point(1)], [[point(0)]], 1, 1),
            ([point(12)], [[point(1)]], 0, 1),
            ([point(0)], [[Box(-1, 3)]], 0, 1),
            ([point(1)], [[point(1)]], 2, 10),
            ([point(1)], [[point(2)]], -2, 1),
        ):
            with self.assertRaises(ValueError):
                ss.enclose(*args)


class Inverse(unittest.TestCase):
    def test_exact(self):
        r = saved("exact")
        self.assertEqual(r["target"], {"energy": ["0", "0"], "gauge_squared_ratio": ["1", "1"]})
        self.assertTrue(r["distinct_masses"])
        self.assertEqual([t["nearest_odd"] for t in r["solutions"]], [43, 85, -43, -85])
        for i, t in enumerate(r["solutions"]):
            self.assertTrue(t["excludes_odd_x"])
            self.assertEqual(t["proof"]["dimension"], 12)
            self.assertLess(Q(t["proof"]["contraction"]), Q("0.001"))
            self.assertGreater(Q(t["proof"]["field_floor"]), Q("0.199"))
            for j in range(i):
                for key in ("planck_squared", "Z", "x"):
                    self.assertTrue(
                        matching.disjoint(
                            dilation.extract(t, key), dilation.extract(r["solutions"][j], key)
                        )
                    )

    def test_bands(self):
        for k in ("positive", "demo"):
            r = saved(k)
            self.assertEqual(len(r["solutions"]), 4)
            self.assertTrue(r["distinct_masses"])
            e = dilation.extract(r["target"], "energy")
            self.assertEqual(e.hi - e.lo, Q(2, 10**10))
            for i, t in enumerate(r["solutions"]):
                self.assertLess(Q(t["proof"]["contraction"]), Q("0.23"))
                s = t["response"]
                self.assertGreater(
                    dilation.extract(s["energy"], "log_planck_squared").scale((-1) ** i).lo, 0
                )
                self.assertLess(
                    dilation.extract(s["log_gauge_squared"], "log_abs_x").scale((-1) ** i).hi, 0
                )
                self.assertLess(
                    dilation.extract(s["log_gauge_squared"], "log_planck_squared").hi, 0
                )

    def test_control_derivative(self):
        r = saved("exact")["solutions"][0]
        x, y, z = (Q(a) for a in r["controls"])
        c = tuple(map(Q, r["center"]))
        e = fb.data((x, y, z), c, vary=True).energy
        with self.assertRaises(ValueError):
            fb.data((x, y, z), c)
        self.assertGreater(e.grad[11].lo, 0)
        self.assertEqual(e.hess.get((10, 11), fb.ZERO), fb.ZERO)
        self.assertEqual(len(matching_bounds.GAUGE), 12)
        self.assertEqual(matching_bounds.GAUGE, (Q(-1, 100), 0, 2, 2, 3, 1, 1, 0, 0, 0, 0, 0))

    def test_no_solver(self):
        with (
            patch.object(matching_search, "samples", side_effect=AssertionError),
            patch.object(matching_search, "ref_center", side_effect=AssertionError),
            patch.object(matching_search, "intersections", side_effect=AssertionError),
        ):
            for k in ("demo", "more", "less", "tile"):
                z = saved(k)
                self.assertEqual(matching.audit(z), z)

    def test_tamper(self):
        for k in ("Z", "G", "center", "x", "controls", "planck_squared"):
            z = saved("exact")
            z["solutions"][0][k][0] = "1"
            with self.assertRaises((ValueError, ArithmeticError)):
                matching.audit(z)
        z = saved("demo")
        z["solutions"][0]["response"]["energy"]["log_G"][0] = "0"
        with self.assertRaises(ValueError):
            matching.audit(z)
        z = saved("demo")
        z["solutions"][1] = z["solutions"][0]
        with self.assertRaises(ValueError):
            matching.audit(z)

    def test_inputs(self):
        for edits in (
            {"mode": "bad"},
            {"energy": False},
            {"ppm": 1.2},
            {"ppm": -(10**6)},
            {"x": 5},
            {"band": 0},
        ):
            with self.assertRaises(ValueError):
                matching.study(load("demo") | edits)
        for a in (0, 2, False, 1.3, 117):
            with self.assertRaises(ValueError):
                matching.study(load("tile") | {"x": a})
        with self.assertRaises(ValueError):
            matching.observe(saved("tile"), {"mode": "continuous"})

    def test_brackets(self):
        for key in ("tile", "mirror", "far", "back", "drift", "previous"):
            s = saved(key)
            a, b = s["sectors"]
            self.assertEqual(a["flux"][-1] + 8, b["flux"][-1])
            self.assertLess(flux.energy(a).hi, 0)
            self.assertLess(0, flux.energy(b).lo)
            for w in (a, b):
                self.assertEqual(flux.project(w["raw"]), tuple(w["flux"]))
                self.assertGreater(Q(w["proof"]["wall_floor"]), 0)
            for j in range(1, 8):
                self.assertFalse(flux.image(*a["flux"][:2], a["flux"][-1] + j))
        for key in ("tile", "back"):
            self.assertLess(
                dilation.extract(saved(key)["sectors"][1], "gauge_ppm").absolute().hi, 500
            )

    def test_damaged_lattice(self):
        for k in ("flux", "raw", "gauge_ppm"):
            z = saved("tile")
            z["sectors"][0][k][0] = 51
            with self.assertRaises((ValueError, ArithmeticError)):
                matching.audit(z)

    def test_certificates(self):
        for k in inputs():
            z = saved(k)
            c = matching_lean.certificate(z)
            self.assertEqual((EX / (k + ".lean")).read_text(), c)
            self.assertIn("#print axioms Matching.uniform", c)
            self.assertIn("#print axioms LocalInverse.response", c)
            self.assertNotIn("sorry", c)

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/matching.json").read_text())
        self.assertEqual(matching.replay(OUT / "positive.json"), z["results"]["positive"])
        self.assertEqual(matching.replay(OUT / "tile.json"), z["results"]["tile"])
        self.assertEqual(z["results"]["less"]["status"], "no_witness")

    def test_cli_and_svg(self):
        for k in ("demo", "tile"):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(matching.main(["--audit", str(OUT / (k + ".json"))]), 0)
                matching.summary(saved(k))
            self.assertIn("CERTIFICATES_CHECKED", out.getvalue())
        ElementTree.parse(OUT / "branches.svg")
