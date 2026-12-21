"""Regression tests for shared unknowns, nested hypotheses and robust experimental design."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from itertools import product
from pathlib import Path
from random import Random

from sympy import Rational as Q
from sympy import symbols

from physics_cas import measure
from physics_cas.affine import Correlated, Form
from physics_cas.bands import Band, Region, dot, unit
from physics_cas.design import Span
from physics_cas.polytope import (
    axis_bands,
    extent,
    support_slope,
    union,
    vertices,
    widest,
)
from physics_cas.validated import ONE, ZERO, Interval, System, Unresolved, integrate

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/joint"
REPORTS = ROOT / "reports/joint"


def manual():
    return {
        "kind": "lab",
        "joint": {"bounds": {"a": ["-1", "1"], "b": ["-1", "1"]}, "target": "a"},
        "outputs": {"sum": "a+b", "difference": "a-b", "duplicate": "a+b"},
        "models": {
            "demo": {
                "lab": {
                    "kind": "flow",
                    "variables": ["x"],
                    "rates": ["0"],
                    "parameters": ["a", "b"],
                }
            }
        },
        "scenes": {"test": {"at": "0", "initial": {"x": "0"}}},
        "probes": {
            name: {"channel": name, "scene": "test", "at": "0", "error": "1/8"}
            for name in ("sum", "difference", "duplicate")
        },
        "observed": {"sum": "0"},
    }


class Correlation(unittest.TestCase):
    def encloses(self, f, z, value):
        c, row, e = f.fractions()
        self.assertLessEqual(abs(c + dot(row, z) - value), e)

    def test_primitives_with_signed_inverse(self):
        x = Form.variable(Span(Q(-8, 3), Q(-3, 2)), 2, 0)
        y = Form.variable(Span(Q(1, 5), Q(6, 5)), 2, 1)
        for t, u in product([Q(-1), Q(-1, 7), Q(0), Q(1, 3), Q(1)], repeat=2):
            a, b = Q(-25, 12) + Q(7, 12) * t, Q(7, 10) + u / 2
            self.encloses(x, (t, u), a)
            self.encloses(y, (t, u), b)
            self.encloses(x * y, (t, u), a * b)
            self.encloses(x.inverse() * y, (t, u), b / a)
            self.encloses((x + y).divide(7), (t, u), (a + b) / 7)
            self.encloses(ONE + x * Interval.point(Q(1, 5)), (t, u), 1 + a / 5)
            self.encloses(y.inverse(), (t, u), 1 / b)
        with self.assertRaises(Unresolved):
            Form.variable(Span(Q(-1), Q(1)), 1, 0).inverse()
        with self.assertRaises(ValueError):
            Form.constant(x, 1)

    def test_affine_exact_cancellation(self):
        x = Form.variable(Span(Q(-1), Q(3)), 1, 0)
        self.assertEqual((x + -x).interval(), ZERO)
        self.assertGreater((x.interval() + (-x).interval()).hi, 0)
        self.assertEqual((x * ONE).interval(), x.interval())

    def test_rational_ode_at_shared_points(self):
        t, x, p = symbols("t x p")
        system = System(t, (x, p), (-p * x**2, 0), {"x": x, "rate": 1 / x + p * t})
        state = [Form.constant(ONE, 1), Form.variable(Span(Q(3, 4), Q(5, 4)), 1, 0)]
        values, _ = integrate(
            Correlated(system, 1), 0, state, [Q(-1, 8), Q(1, 8)], step=Q(1, 32), order=8
        )
        for at, row in values.items():
            for z in map(Q, ("-1", "-1/3", "0", "1/2", "1")):
                a = 1 + z / 4
                self.encloses(row["x"], (z,), 1 / (1 + a * at))
                self.encloses(row["rate"], (z,), 1 + 2 * a * at)


class Geometry(unittest.TestCase):
    def test_vertices_against_fourier_motzkin(self):
        rng = Random(33)
        for n in (1, 2, 3, 4):
            box = (Span(Q(-2), Q(2)),) * n
            for _ in range(5):
                constraints = []
                for _ in range(2):
                    row = tuple(Q(rng.randrange(-4, 5), rng.randrange(1, 6)) for _ in box)
                    b = Q(rng.randrange(-6, 7), 3)
                    constraints.append(Band(row, b, b + Q(rng.randrange(4), 3)))
                poly = Region(n, axis_bands(box) + constraints)
                pts = vertices(box, constraints)
                self.assertEqual(poly.point is None, not pts)
                for point in pts:
                    poly.check_point(point)
                if pts:
                    for j in range(n):
                        span = poly.project(unit(n, j))
                        self.assertEqual(
                            extent(x[j] for x in pts), Span(span.lo.value, span.hi.value)
                        )

    def test_empty_face_and_degenerate(self):
        box = (Span(Q(-1), Q(2)),) * 2
        self.assertFalse(vertices(box, [None]))
        self.assertFalse(vertices(box, [Band((0, 0), 1, 2)]))
        self.assertEqual(vertices(box, [Band((1, 1), 4, 4)]), ((2, 2),))
        self.assertEqual(len(vertices(box, [Band((1, 1), 1, 1)])), 2)
        intervals = [Span(0, 1), Span(-1, 0), Span(2, 2)]
        self.assertEqual(union(intervals), [Span(-1, 1), Span(2, 2)])

    def test_common_future_reading_on_edge_and_point(self):
        def v(y, x, j):
            return Q(y), Q(x), j, (Q(x),)

        edge = [v(0, 0, 0), v(2, 2, 0)]
        width, a, b = widest([edge, [v(1, 4, 1), v(1, 5, 1)]])
        self.assertEqual((width, a, b), (4, v(1, 1, 0), v(1, 5, 1)))
        self.assertEqual(widest([edge, [v(2, 9, 1)]])[0], 7)
        self.assertEqual(widest([edge, [v(3, 9, 1)]])[0], 0)
        self.assertIsNone(widest([[]]))
        self.assertEqual(support_slope([(Q(0), Q(0)), (Q(1), Q(-3))]), -3)


class Inversion(unittest.TestCase):
    def test_narrow_direction_and_plan(self):
        r = measure.experiment(manual()).report
        self.assertEqual(r["projections"]["a"]["inner"], [["-1", "1"]])
        self.assertEqual(r["relation"]["coefficients"], {"a": "1", "b": "1"})
        self.assertEqual(r["relation"]["relative_width"], "1/16")
        plan = r["recommendation"]
        self.assertEqual(plan["next"], "difference")
        self.assertTrue(plan["minimax_certified"])
        self.assertEqual(plan["bounds"]["difference"]["upper"], "1/4")
        self.assertEqual(plan["bounds"]["difference"]["lower"], "1/4")
        self.assertEqual(plan["bounds"]["duplicate"]["lower"], "2")
        self.assertEqual(r["predictions"]["duplicate"], [["-1/4", "1/4"]])

    def test_nested_sparse_supports_and_minimum(self):
        data = manual()
        data["joint"]["optional"] = ["a", "b"]
        data["observed"] = {"sum": "1", "difference": "1"}
        run = measure.experiment(data)
        self.assertEqual(
            [c["status"] for c in run.report["models"]],
            ["REJECTED", "COMPATIBLE", "REJECTED", "COMPATIBLE"],
        )
        self.assertEqual(
            run.report["minimum"], {"count": 1, "supports": [["a"]], "certified": True}
        )
        self.assertEqual(run.report["models"][1]["equations"]["output.difference"], "a")
        self.assertIn("Generated.measurements", run.certificate())
        data["observed"] = {"sum": "1"}
        r = measure.experiment(data).report
        self.assertEqual(r["minimum"]["supports"], [["a"], ["b"]])

    def test_bias_is_shared(self):
        data = manual()
        data["bias"] = {"instrument": "1"}
        for p in data["probes"].values():
            p.update(instrument="instrument")
        data["observed"]["duplicate"] = "1"
        self.assertEqual(measure.experiment(data).report["status"], "REJECTED")
        data["bias"]["second"] = "1"
        data["probes"]["duplicate"]["instrument"] = "second"
        r = measure.experiment(data).report
        self.assertEqual(r["status"], "ENCLOSED")
        self.assertEqual(r["coordinates"], ["a", "b", "bias.instrument", "bias.second"])

    def test_initial_value_is_the_same_in_different_scenes(self):
        d = manual()
        d["models"]["demo"]["lab"].update(parameters=["a"], rates=["a"])
        d["scenes"] = {
            "test": {"at": "0", "initial": {"x": "b"}},
            "late": {"at": "-1", "initial": {"x": "b"}},
        }
        d["outputs"] = {k: "x" for k in d["probes"]}
        d["probes"]["difference"]["scene"] = "late"
        d["observed"] = {"sum": "0", "difference": "1"}
        # The default step 1/40 requires outward rounding on a binary grid.
        for name, low, high in (("a", Q(3, 4), Q(1)), ("b", Q(-1, 8), Q(1, 8))):
            v = measure.experiment(d).report["projections"][name]
            a, b = map(Q, v["outer"][0])
            u, w = map(Q, v["inner"][0])
            self.assertTrue(a <= low <= u <= w <= high <= b)
            self.assertLess((b - a) - (w - u), Q(1, 10**30))
        r = measure.experiment(d | {"step": "1/8"}).report
        self.assertEqual(r["projections"]["a"]["inner"], [["3/4", "1"]])
        self.assertEqual(r["projections"]["b"]["inner"], [["-1/8", "1/8"]])

    def test_keep_unknown_and_fail_closed(self):
        data = manual()
        data["outputs"]["difference"] = "(a-b)/(a-b)"
        data["joint"].update(budget=1, optional=["a"])
        run = measure.experiment(data)
        self.assertEqual(run.report["status"], "UNRESOLVED")
        self.assertIsNone(run.report["recommendation"])
        self.assertEqual(run.report["projections"]["a"]["outer"], [["-1", "1"]])
        self.assertEqual(run.report["models"][0]["status"], "UNRESOLVED")
        with self.assertRaises(ValueError):
            run.certificate()

    def test_subdivision_and_rejection(self):
        d = manual()
        d["outputs"]["sum"] = "a^2"
        d["joint"].update(depth=9)
        d["observed"] = {"sum": "3/4"}
        r = measure.experiment(d).report
        outer = r["projections"]["a"]["outer"]
        self.assertEqual(len(outer), 2)
        self.assertLess(Q(outer[0][1]), 0)
        self.assertGreater(Q(outer[1][0]), 0)
        d["observed"] = {"sum": "-1"}
        self.assertEqual(measure.experiment(d).report["status"], "REJECTED")

    def test_malformed_or_unused(self):
        for update in (
            {"depth": -1},
            {"depth": True},
            {"target": "typo"},
            {"optional": ["a", "a"]},
            {"optional": ["c"]},
            {"budget": 0},
            {"bounds": {"a": ["-1", "1"], "b": ["0", "0"]}},
            {"typo": True},
        ):
            d = manual()
            d["joint"].update(update)
            with self.assertRaises(ValueError):
                measure.experiment(d)
        d = manual()
        d["joint"]["bounds"]["unused"] = ["0", "1"]
        with self.assertRaisesRegex(ValueError, "используются"):
            measure.experiment(d)
        d = manual()
        d["scan"] = {}
        with self.assertRaises(ValueError):
            measure.experiment(d)
        d = manual()
        d["probes"]["duplicate"]["cost"] = 3
        with self.assertRaises(ValueError):
            measure.experiment(d)
        d = manual()
        d["models"]["demo"] = {}
        with self.assertRaises(ValueError):
            measure.experiment(d)


class Reproduction(unittest.TestCase):
    def test_sources(self):
        fall = measure.replay(REPORTS / "fall.json")
        self.assertEqual(fall.report["minimum"]["count"], 0)
        self.assertEqual(fall.certificate(), (EXAMPLES / "fall.lean").read_text())
        self.assertEqual(fall.report["projections"]["r"]["inner"], [["3/4", "5/4"]])
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stderr(io.StringIO()),
            redirect_stdout(io.StringIO()),
        ):
            p = Path(d) / "report.json"
            p.write_text(json.dumps(fall.report | {"minimum": None}))
            self.assertEqual(measure.main(["--replay", str(p)]), 1)
            self.assertEqual(
                measure.main([str(EXAMPLES / "fall.toml"), "--bounds", "--json", str(p)]), 0
            )
            self.assertEqual(p.read_bytes(), (REPORTS / "fall.json").read_bytes())

    def test_new_observation_and_competing_goals(self):
        initial = measure.replay(REPORTS / "dilaton.json")
        r = initial.report
        self.assertEqual(r["recommendation"]["next"], "electric")
        self.assertTrue(r["recommendation"]["minimax_certified"])
        self.assertEqual(r["relation"]["coefficients"], {"a": "1", "u": "20"})
        other = json.loads((REPORTS / "gradient.json").read_text())
        self.assertEqual(r["cells"], other["cells"])
        self.assertEqual(other["recommendation"]["next"], "clock")
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            p = Path(d) / "updated.json"
            code = measure.main(
                [
                    "--resume",
                    str(REPORTS / "field.json"),
                    "--read",
                    "clock=1358744/1000000",
                    "--json",
                    str(p),
                ]
            )
            self.assertEqual(code, 0)
            self.assertEqual(p.read_bytes(), (REPORTS / "updated.json").read_bytes())

    def test_discovery_and_counterexample(self):
        for name, key in (("discovery", "a"), ("linear", "b")):
            r = measure.replay(REPORTS / (name + ".json")).report
            self.assertEqual(r["minimum"]["supports"], [[key]])
            self.assertNotIn("geometry", r["input"]["observed"])
            self.assertIn("geometry", r["predictions"])
