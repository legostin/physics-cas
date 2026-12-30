"""Stationary branches with exact solutions and the twist-four application."""

import contextlib
import io
import json
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from math import sqrt
from pathlib import Path

import numpy as np

from physics_cas import (
    barrier,
    barrier_heat,
    barrier_lean,
    barrier_model,
    lab,
    workflow,
)
from physics_cas.barrier_paths import build
from physics_cas.second_order import lift, variables
from physics_cas.stationary import BranchError, Family
from physics_cas.stationary_work import work
from research.barrier_direct import P, direct, stencil
from research.barrier_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(name):
    return json.loads((OUT / f"{name}.json").read_text())


def toy(y):
    x, z = variables(y)
    return x - x**3 / 3 + (z - x * x) ** 2 / 2, -x, z - 3 * x, 1.0


class Derivatives(unittest.TestCase):
    def test_jet(self):
        x, y = variables([2.0, -3.0])
        f = (x * y).exp().log() + 4 / x + y**3
        self.assertAlmostEqual(f.value, -31)
        np.testing.assert_allclose(f.grad, [-4.0, 29.0], atol=1.0e-12)
        np.testing.assert_allclose(f.hess, [[1.0, 1.0], [1.0, -18.0]], atol=1.0e-12)
        np.testing.assert_array_equal((x**0).grad, [0.0, 0.0])

    def test_chain_rule(self):
        x, y = variables([0.5, 0.6])
        a, b = x / y, (y**3).exp()
        u, v = variables([a.value, b.value])
        f = u * v**2 + 1 / u
        g = lift((a, b), f.value, f.grad, f.hess)
        r = a * b**2 + 1 / a
        self.assertEqual(r.value, g.value)
        np.testing.assert_allclose(r.grad, g.grad)
        np.testing.assert_allclose(r.hess, g.hess)

    def test_gram_matrices(self):
        fields = variables([192, 124, 1248, 93, 197, 0.012])
        a, b = (barrier_heat.metric(fields[:-1], fields[-1], v) for v in (False, True))

        def gram(row):
            r, s, t = [x.value for x in row[2:5]]
            return np.array([[r, s / 2], [s / 2, t]])

        np.testing.assert_allclose(gram(a) @ gram(b), np.eye(2), atol=1.0e-13)

    def test_polynomial(self):
        self.assertEqual(len(P), 5)
        self.assertEqual(sum(P), int(np.prod(range(9, 17), dtype=np.int64)))
        self.assertEqual(P[0], 105 * 9 * 11 * 13 * 15)
        x = np.array([0.0, 0.5, 3.0, 10.0])
        v, d, h = barrier_heat.wall_polynomial(x)
        self.assertEqual(v[0], 1680)
        eps = 1e-6
        hi, lo = (barrier_heat.wall_polynomial(u) for u in (x + eps, x - eps))
        for j, v in enumerate((d, h)):
            np.testing.assert_allclose((hi[j] - lo[j]) / (2 * eps), v, rtol=2.0e-8)

    def test_image_count(self):
        self.assertEqual(len(stencil(1450)), 7607)
        self.assertEqual(len(stencil(2200)), 61415)

    def test_excluded_geometry(self):
        x = variables([185, 120, 1243, 93, 197, 0.026])
        with self.assertRaises(ValueError):
            barrier_heat.evaluate(x[:-1], x[-1])

    def test_gradient_and_curvature(self):
        # Nonzero tilt and three nonzero shears, away from both stationary points.
        y = barrier_model.MINIMUM.copy() + np.linspace(-0.025, 0.08, 10)
        h = np.linspace(0.19, -0.21, 10)
        eps = 1.0e-4
        for mode in ({"order": 64}, {"winding": direct, "cut": 1450}):
            lo, mid, hi = [barrier_model.pieces(y + z * eps * h, **mode) for z in (-1, 0, 1)]
            for left, jet, right in zip(lo[:3], mid[:3], hi[:3], strict=True):
                slope = (right.value - left.value) / (2 * eps)
                curvature = (right.grad - left.grad) / (2 * eps)
                self.assertAlmostEqual(jet.grad @ h, slope, delta=2.0e-7 * max(1.0e-5, abs(slope)))
                np.testing.assert_allclose(jet.hess @ h, curvature, rtol=2.0e-6, atol=1.0e-9)
                np.testing.assert_allclose(jet.hess, jet.hess.T, atol=1.0e-13)

    def test_roundtrip_fields(self):
        t = np.linspace(-0.04, 0.08, 10)
        np.testing.assert_allclose(
            barrier_model.coordinates(*barrier_model.physical(t)), t, atol=2.0e-13
        )
        base, _ = barrier_model.physical(barrier_model.MINIMUM)
        end, _ = barrier_model.physical(t)
        self.assertAlmostEqual(
            np.log(np.prod(end / base)), barrier_model.VOLUME @ (t - barrier_model.MINIMUM)
        )


class Analytic(unittest.TestCase):
    def setUp(self):
        self.f = Family(toy, [1, 0])
        self.low = self.f.at([-1, 1], [0.0, 0.0], 0)
        self.high = self.f.at([1, 1], [0.0, 0.0], 1)

    def test_transverse_relaxation(self):
        for x in [-0.8, 0.3, 0.9]:
            p, pressure = self.f.profile([x, 0], [0.2, 0.1], x)
            self.assertAlmostEqual(p.y[1], x**2 - 0.1)
            self.assertAlmostEqual(pressure, 0.5 - x**2 + 0.2 * x)
            self.assertAlmostEqual(p.curvature, -2 * x + 0.2)
            np.testing.assert_allclose(p.tangent, [1.0, 2 * x])

    def test_normal_form(self):
        z = self.f.fold(self.low, self.high, [1, 0])
        self.assertAlmostEqual(z.t, 1.0)
        np.testing.assert_allclose(z.point.y, 0.0, atol=1e-10)
        self.assertAlmostEqual(z.cubic, -2.0)
        self.assertAlmostEqual(z.forcing, -1.0)
        self.assertAlmostEqual(z.normal_form, 4 / 3)

    def test_joint_turning(self):
        cutoff = (3 - sqrt(5)) / 2
        direction = np.array([0.5, cutoff / 2])
        d = np.array([-1.0, cutoff])
        b = direction[1]

        # After minimizing over z the stationary equation has discriminant
        # proportional to 1 - (a + 3 b) t + b^2 t^2.
        def exact(t):
            u, v = direction + d * t
            return 2 / (u + 3 * v + sqrt((u + 3 * v) ** 2 - 4 * v * v))

        f = self.f.fold(self.low, self.high, direction)
        self.assertAlmostEqual(f.t, exact(0.0))
        self.assertLess(f.t, 1.0)
        self.assertAlmostEqual(f.point.y[0], b * f.t)
        h = 1.0e-4
        self.assertAlmostEqual(f.derivative(d), (exact(h) - exact(-h)) / (2 * h))
        bend, shift = self.f.bend(f, direction, d)
        self.assertAlmostEqual(bend, (exact(h) + exact(-h) - 2 * exact(0)) / h**2, places=6)
        self.assertAlmostEqual(shift, b * f.derivative(d) + cutoff * f.t)

    def test_response(self):
        g = self.high.response() - self.low.response()
        self.assertAlmostEqual(g[0, 1], 3.0)
        self.assertAlmostEqual(g[1, 0], 3.0)
        a, b = 0.1, 0.03

        def gap(u, v):
            return 4 / 3 * (1 - u - 3 * v + v * v) ** 1.5

        delta = work(self.f, self.low, self.high, [a, b], 5)
        self.assertAlmostEqual(delta[2], gap(a, b) - gap(a, 0) - gap(0, b) + gap(0, 0), places=12)
        self.assertAlmostEqual(delta[3], gap(a, b) - gap(0, 0), places=12)

    def test_tiny_work(self):
        u, v = 1.0e-35, 1.0e-30
        a, b, mixed, total = work(self.f, self.low, self.high, [u, v], 3)
        self.assertAlmostEqual(mixed / (u * v), 3.0)
        self.assertAlmostEqual(a / u, -2.0)
        self.assertAlmostEqual(b / v, -6.0)
        self.assertLess(total, 0.0)

    def test_wrong_sign(self):
        with self.assertRaises(BranchError):
            self.f.fold(self.low, self.high, [-1, 0])
        with self.assertRaises(BranchError):
            self.f.at([1, 1], [0, 0], 0)
        with self.assertRaises(BranchError):
            self.f.fold(self.high, self.low, [1, 0])
        with self.assertRaises(BranchError):
            Family(toy, [0, 0])

    def test_spectator(self):
        def negative(y):
            return *toy(y)[:-1], -1.0

        with self.assertRaises(BranchError):
            Family(negative, [1, 0]).at([-1.0, 1.0], [0, 0])


class Physics(unittest.TestCase):
    def test_reproduction(self):
        r = build(64)
        self.assertAlmostEqual(r.height / r.energy, 1.01551010, places=7)
        self.assertAlmostEqual(np.exp(r.s.coordinate - r.m.coordinate), 2.19450433, places=7)
        np.testing.assert_allclose(r.axes, [2.35661569, 3.69171889], rtol=1.0e-8)
        for j, p in enumerate((r.m, r.s)):
            self.assertEqual(sum(np.linalg.eigvalsh(p.energy.hess) < 0), j)
            self.assertGreater(min(p.transverse, p.spectator), 0.0)
            self.assertAlmostEqual(p.tangent @ barrier_model.VOLUME, 1.0, places=11)

    def test_barrier_and_merger(self):
        r = saved("demo")
        self.assertEqual(r["fold"], saved("refined")["fold"])
        self.assertTrue(0.98473 < float(r["fold"]["threshold"]) < 0.98474)
        self.assertTrue(0.9866 < float(saved("fixed")["threshold"]) < 0.9868)
        self.assertLess(float(r["cubic"]), 0)
        self.assertLess(float(r["forcing"]), 0)
        self.assertAlmostEqual(
            float(r["pairs"][-1]["amplitude"]), float(r["normal_amplitude"]), places=3
        )
        self.assertEqual([float(saved(k)["fold"]["threshold"]) for k in ("left", "right")], [1, 1])

    def test_local_and_nonlocal(self):
        unit = saved("unit")["response"]
        self.assertEqual(unit, saved("joint")["response"])
        self.assertTrue(3.138e-36 < float(unit["mixed"]) < 3.139e-36)
        self.assertLess(float(saved("reverse")["response"]["mixed"]), 0.0)
        data = saved("controls")
        self.assertEqual(len(data["fold_checks"]), 4)
        self.assertTrue(0.000215 < float(data["separate"][2]["relative"]) < 0.000216)
        self.assertEqual(
            [row["threshold"] for row in data["fold_checks"]],
            [row["augmented"] for row in data["fold_checks"]],
        )
        self.assertEqual(data["unit_work"]["digits"], 65)
        self.assertEqual(data["unit_work"]["residual_below"], "1e-39")

    def test_sampled_boundary(self):
        r = saved("curve")
        opt = r["candidate"]
        self.assertEqual(opt["threshold"], saved("test")["fold"]["threshold"])
        self.assertTrue(0.5137 < float(opt["share"]) < 0.5138)
        for row in r["curve"]:
            self.assertGreater(Q(row["bend"]), 0)
            self.assertGreaterEqual(Q(row["threshold"]), Q(opt["threshold"]))
            self.assertGreater(Q(row["wall_curvature"]), 0)

    def test_zero(self):
        r = barrier.observe(saved("unit"), {"bulk": 0, "wall": 0})
        self.assertTrue(all(Q(s) == 0 for s in r["response"].values()))
        self.assertEqual(r["minimum"], r["reference"]["minimum"])


class Lifecycle(unittest.TestCase):
    def test_inputs(self):
        cases = (
            ("demo", "share", -1),
            ("demo", "share", "1/0"),
            ("demo", "share", 0.5),
            ("demo", "extra", 1),
            ("unit", "nodes", 2),
            ("unit", "bulk", True),
            ("unit", "wall", "1e9"),
            ("unit", "wall", -1001),
            ("unit", "bulk", str(10**31)),
            ("curve", "divisions", 65),
            ("curve", "samples", 1),
            ("fixed", "order", 8),
        )
        for case, k, x in cases:
            with self.subTest(case=case, key=k), self.assertRaises(ValueError):
                barrier.study(load(case) | {k: x})
        for data in ([], True, 0, None, {}, {"mode": []}):
            with self.assertRaises(ValueError):
                barrier.study(data)
        with self.assertRaises(ValueError):
            barrier.observe(saved("unit"), {"mode": "map"})

    def test_replay_mutation(self):
        for name, key in (
            ("demo", "fold"),
            ("unit", "response"),
            ("curve", "candidate"),
            ("fixed", "axes"),
        ):
            row = barrier.replay(OUT / (name + ".json"))
            row[key] = {}
            with self.assertRaises(ValueError):
                barrier.audit(row)
            self.assertEqual(barrier.study(saved(name)["input"]), saved(name))

    def test_lean(self):
        for name in inputs():
            s = barrier_lean.certificate(saved(name))
            self.assertEqual(s, (EX / f"{name}.lean").read_text())
            self.assertIn("#print axioms Barrier.profile", s)
            self.assertNotIn("sorry", s)

    def test_recipe(self):
        r = workflow.run(FLOW)
        self.assertEqual(lab.encode(r), (ROOT / "reports/workflow/barrier.json").read_text())
        for k in inputs():
            self.assertEqual(r["results"][k], saved(k))

    def test_cli(self):
        original = deepcopy(saved("unit"))
        with tempfile.TemporaryDirectory() as td, contextlib.redirect_stdout(io.StringIO()):
            f = Path(td) / "run.json"
            self.assertEqual(barrier.main([str(EX / "unit.toml"), "--json", str(f)]), 0)
            self.assertEqual(barrier.main(["--audit", str(f)]), 0)
            self.assertEqual(barrier.main(["--replay", str(f)]), 0)
            self.assertEqual(
                barrier.main(["--resume", str(f), "--read", str(EX / "reverse.toml")]), 0
            )
            self.assertEqual(json.loads(f.read_text()), original)
        self.assertEqual(saved("unit"), original)
