"""Discrete images, rigorous enclosures and independent checks of local minima."""

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from unittest.mock import patch

import mpmath as mp
import numpy as np

from physics_cas import barrier_model as model
from physics_cas import box_jet as jet
from physics_cas import flux, flux_bounds, flux_lean, flux_theta, lab, workflow
from physics_cas.box_jet import ONE, UNIT, ZERO, Enclosure, Jet, axis, exact
from research.flux_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(name):
    return json.loads((OUT / (name + ".json")).read_text())


def mpq(q):
    return mp.mpf(q.numerator) / q.denominator


class Interval(unittest.TestCase):
    def contains(self, v, q):
        self.assertLessEqual(v.lo, q * ONE)
        self.assertGreaterEqual(v.hi, q * ONE)

    def test_exact(self):
        for x, y in product([Q(-1, 7), Q(1, 11), Q(-21), Q(5, 2)], repeat=2):
            a, b = exact(x), exact(y)
            self.contains(a * b, x * y)
            self.contains(a - b, x - y)
            self.contains(a.inverse(), 1 / x)
            self.contains(a**-2, x**-2)
            self.contains(a.divide(7), x / 7)
            self.contains(-3 * a, -3 * x)
            self.contains(Q(-7, 6) * b, Q(-7, 6) * y)
        self.assertEqual(jet.sqrt_hi(Q(4, 25)), Q(2, 5))
        self.assertGreater(jet.sqrt_hi(2) ** 2, 2)

    def test_exp(self):
        with mp.workdps(100):
            self.contains(jet.pi(), mp.pi)
            for x in [Q(0), Q(1, 10**55), Q(5, 6), Q(4), Q(57), Q(99), Q(512)]:
                self.contains(exact(x).exp_negative(), mp.exp(-mpq(x)))
            y = Enclosure(1, ONE * 512)
            self.contains(y.exp_negative(), mp.exp(-mp.mpf(1) / ONE))
            self.contains(y.exp_negative(), mp.exp(-512))
        self.assertEqual(exact(0).exp_negative(), UNIT)

    def test_guards(self):
        with self.assertRaises(ValueError):
            Enclosure(2, 1)
        with self.assertRaises(TypeError):
            exact(1.0)
        with self.assertRaises(ZeroDivisionError):
            Enclosure(-1, 1).inverse()
        with self.assertRaises(ValueError):
            UNIT.divide(-1)
        for x in (-1, 513):
            with self.assertRaises(ValueError):
                exact(x).exp_negative()
        with self.assertRaises(ValueError):
            (axis(0) + 1).exp_zero()

    def test_mixed_jet(self):
        x, y = axis(0), axis(1)
        g = (2 * x - 3 * y).exp_zero() * (1 - x * y)
        self.assertEqual(g.value, UNIT)
        self.assertEqual(g.grad, {0: exact(2), 1: exact(-3)})
        self.assertEqual(g.hess, {(0, 0): exact(4), (0, 1): exact(-7), (1, 1): exact(9)})
        h = (2 + x + 3 * y) ** -1
        self.contains(h.grad[1], Q(-3, 4))
        self.contains(h.hess[0, 1], Q(3, 4))
        self.assertEqual((x**0).value, UNIT)
        self.assertEqual(x**1, x)

    def test_moments(self):
        x, y = axis(0), axis(1)
        # exp(-3*(2+x*y)-4*(1+x-y)) - 2 exp(-2*(2+x*y))
        f = flux_theta.block((2 + x * y, 1 + x - y), [(1, (3, 4)), (-2, (2, 0))])
        with mp.workdps(100):
            a, b = mp.exp(-10), mp.exp(-4)
            self.contains(f.value, a - 2 * b)
            self.contains(f.grad[0], -4 * a)
            self.contains(f.hess[0, 1], -19 * a + 4 * b)

    def test_gram(self):
        m = {(0, 0): exact(5), (0, 1): exact(-2), (1, 1): exact(2)}
        self.assertTrue(all(v.lo > 0 for v in jet.ldl(m, 2, Q(9, 10))))
        c = jet.gram(m, 2, Q(9, 10))
        self.assertLess(2 * (c["residual"] + 1), c["diagonal"] - Q(9, 10) * c["grid"])
        for test in (jet.ldl, jet.gram):
            with self.assertRaises(ArithmeticError):
                test(m, 2, 1)
        with self.assertRaises(ArithmeticError):
            jet.gram(m, 2, 0, Q(1, 10))
        with self.assertRaises(ArithmeticError):
            jet.ldl(m, 2, Q(9, 10), Q(1, 10))

    def test_series(self):
        flux_theta.verify_tail()
        for dual in (True, False):
            t = Jet(UNIT)
            with self.assertRaises(ValueError):
                flux_theta.plane(t, t, t, dual)
        with self.assertRaises(ValueError):
            flux_theta.evaluate([Jet(exact(100))] * 5, Jet(exact(Q(1, 10))), Jet(UNIT))
        self.assertEqual(ZERO, exact(Q(0, 5)))


class Classes(unittest.TestCase):
    def test_fibers(self):
        for x, y, z in product(range(-5, 6), range(-4, 5), range(-8, 8)):
            ok = x % 2 == y % 2 and (z + 4) % 8 == 2 * x * y % 8
            self.assertEqual(ok, flux.image(x, y, z))
            if not ok:
                continue
            for i, j in ((0, 0), (7, -3), (-4, 9)):
                a = flux.lift(x, y, z, i, j)
                self.assertTrue(flux.available(a))
                self.assertEqual(flux.project(a), (x, y, z))
                self.assertEqual(flux.coordinates(a)["fiber"], [i, j])

    def test_exhaust(self):
        for row in product(range(8), repeat=5):
            self.assertEqual(flux.available(row), row in ((0, 0, 0, 0, 4), (4, 4, 4, 4, 0)))
        self.assertEqual(flux.project((-4, 4, 4, -4, 79856)), (-1, 1, 79858))
        for k in ("odd", "wrong", "different"):
            self.assertEqual(
                flux.study(load("origin" if k == "odd" else "middle") | load(k))["status"],
                "outside",
            )
        with self.assertRaises(ValueError):
            flux.lift(1, 1, 79858)

    def test_tiny_window(self):
        self.assertEqual(
            flux.window(-14, 14),
            [(x, 1, z) for z in range(-14, 15) for x in (-1, 0, 1) if flux.image(x, 1, z)],
        )
        self.assertEqual(saved("runaway")["rows"], [])
        self.assertEqual(saved("runaway")["zero_runaway"], [79860])

    def test_infinite_fiber(self):
        p = flux.lift(-3, 1, 79838, -7251, 580)
        self.assertEqual(flux.project(p), (-3, 1, 79838))
        for i in range(5):
            q = list(p)
            q[i] += 4
            self.assertFalse(flux.available(q))

    def test_sign_rule(self):
        a, b, c, g = 2, 3, 7, 5
        for x, y, w in product((0, 1, 4), (0, 2, 5), (0, 1, -6)):

            def best(s, x=x, y=y, w=w):
                return min(
                    (s * a - g * w * i) ** 2 + (b + g * w * j) ** 2 + (c - g * i * j) ** 2
                    for i, j in product((x, -x), (y, -y))
                )

            self.assertEqual(
                best(1) - best(-1), 4 * g * min(a * abs(w) * x, b * abs(w) * y, c * x * y)
            )

    def test_runaway(self):
        # h1 decreases, hence X grows at fixed XY. Only the magnetic
        # contribution changes, and the theta sum is unchanged.
        f = model.pieces(model.MINIMUM, flux=(0, 0, 79860))[0]
        self.assertGreater(f.grad[1], 0)
        self.assertAlmostEqual(f.hess[1, 1], 2 * f.grad[1])
        x = model.MINIMUM.copy()
        x[1] -= 2
        self.assertLess(model.pieces(x, flux=(0, 0, 79860))[0].value, f.value)

    def test_simultaneous_flip(self):
        y = model.MINIMUM.copy()
        y[7:] = [0.01, 0.1, -0.08]
        v = model.pieces(y, flux=(-3, 1, 79838))[0]
        z = np.ones(10)
        z[7:9] = -1
        w = model.pieces(y * z, flux=(3, -1, 79838))[0]
        self.assertEqual(v.value, w.value)
        np.testing.assert_array_equal(v.grad, z * w.grad)
        np.testing.assert_array_equal(v.hess, z[:, None] * w.hess * z)


class Bounds(unittest.TestCase):
    def test_values(self):
        a, b, c = map(flux.energy, saved("demo")["rows"])
        self.assertLess(a.hi, 0)
        self.assertTrue(Q("1.64521881051090") < b.lo < b.hi < Q("1.64521881051093"))
        self.assertLess(b.hi, c.lo)
        self.assertTrue(Q("2.7961") < (b - a).lo < (b - a).hi < Q("2.7962"))
        self.assertTrue(Q("2.7776") < (c - b).lo < (c - b).hi < Q("2.7777"))
        self.assertEqual(round((c - a).lo * 100), 557)

    def test_control(self):
        r = saved("control")
        self.assertEqual(r["allowed"], 0)
        self.assertIsNone(r["rows"][1]["raw"])
        self.assertTrue(Q("5.35244e-6") < Q(r["same_minus_opposite"][0]) < Q("5.35245e-6"))
        self.assertEqual(saved("other")["allowed"], 1)

    def test_adversarial(self):
        for name in ("near", "demo", "other"):
            for row in saved(name)["rows"]:
                p = row["proof"]
                self.assertGreater(Q(p["hessian_floor"]), Q("0.19"))
                self.assertGreater(Q(p["wall_floor"]), Q(".016"))
                self.assertLess(Q(p["gradient"]), Q(p["hessian_floor"]) * Q(p["radius"]) / 2)
                g = p["gram"]
                a = np.array(g["hessian"], dtype=object)
                b = np.array(g["factor"], dtype=object)
                res = a - b @ b.T - g["diagonal"] * np.identity(10, dtype=int)
                self.assertEqual(np.max(np.abs(res)), g["residual"])
                self.assertGreaterEqual(
                    g["diagonal"] - 10 * (1 + g["residual"]), g["grid"] * Q(p["center_floor"])
                )

    def test_direct(self):
        row = saved("demo")["rows"][1]
        t = tuple(row["flux"])
        center = tuple(map(Q, row["center"]))
        self.assertEqual(flux_bounds.certify(t, center) | {"raw": row["raw"]}, row)
        with self.assertRaises((ValueError, ArithmeticError)):
            flux_bounds.certify((1, 1, 79858), center)
        with self.assertRaises(ValueError):
            flux_bounds.data(t, center[:-1] + (Q(1),))

    def test_without_search(self):
        with patch.object(flux, "locate", side_effect=AssertionError("search during audit")):
            for k in ("demo", "near", "control", "middle"):
                self.assertEqual(flux.audit(saved(k)), saved(k))

    def test_edits(self):
        for key in ("energy", "proof", "center", "flux", "raw"):
            r = saved("demo")
            r["rows"][1][key] = []
            with self.assertRaises(ValueError):
                flux.audit(r)
        r = saved("demo")
        r["rows"][1]["proof"]["gram"]["hessian"][0][0] += 1
        with self.assertRaises(ValueError):
            flux.audit(r)
        r = saved("demo")
        r["rows"][1]["energy"][0] = "1.64"
        with self.assertRaises(ValueError):
            flux_lean.certificate(r)

    def test_input(self):
        for data in (
            [],
            None,
            False,
            {},
            {"mode": []},
            load("middle") | {"fiber": [0]},
            load("origin") | {"raw": [0, 0, 0, 0, True]},
            load("demo") | {"low": 79854.5},
            load("demo") | {"high": 70000},
            load("demo") | {"low": 79870},
            load("demo") | {"high": 79980},
            load("control") | {"effective": 79859},
            load("demo") | {"sign": 0},
        ):
            with self.assertRaises(ValueError):
                flux.study(data)
        with self.assertRaises(ValueError):
            flux.observe(saved("demo"), {"mode": "sign"})

    def test_recipe(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/flux.json").read_text())
        for k in inputs():
            self.assertEqual(z["results"][k], saved(k))

    def test_lean(self):
        for name in inputs():
            text = flux_lean.certificate(saved(name))
            self.assertEqual(text, (EX / (name + ".lean")).read_text())
            self.assertIn("#print axioms Minimum.isolate", text)
            self.assertNotIn("sorry", text)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as td, contextlib.redirect_stdout(io.StringIO()):
            path = Path(td) / "demo.json"
            self.assertEqual(flux.main([str(EX / "demo.toml"), "--json", str(path)]), 0)
            self.assertEqual(flux.main(["--audit", str(path)]), 0)
            self.assertEqual(flux.main(["--replay", str(path)]), 0)
            self.assertEqual(flux.main(["--resume", str(path), "--read", str(EX / "near.toml")]), 0)
            self.assertEqual(saved("demo"), json.loads(path.read_text()))
