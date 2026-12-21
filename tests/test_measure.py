"""Bounds and failure cases for the measurement planner."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from pathlib import Path

import sympy as sp
from sympy import Rational as Q

from physics_cas import measure, scan
from physics_cas.design import Probe, Span, design
from physics_cas.measure_models import interval, radial
from physics_cas.validated import ONE, ZERO, Interval, System, Unresolved, integrate

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/measure"
REPORTS = ROOT / "reports/measure"
T, X = sp.symbols("t x")


def point(v):
    return Span(Q(v), Q(v))


def probe(name, error=0, group="", cost=1):
    return Probe(name, "trial", "q", Q(0), Q(error), group, cost)


def lab():
    return {
        "kind": "lab",
        "models": {
            "one": {
                "lab": {"kind": "flow", "variables": ["x"], "rates": ["0"], "parameters": ["a"]}
            }
        },
        "outputs": {"q": "a^2", "z": "a"},
        "scenes": {"trial": {"at": "0", "initial": {"x": "0"}}},
        "probes": {
            key: {"at": "0", "scene": "trial", "channel": key, "error": "1/8"} for key in ("q", "z")
        },
        "scan": {"parameter": "a", "interval": ["-2", "2"], "depth": 8, "plan_depth": 7},
        "observed": {"q": "1"},
    }


class Arithmetic(unittest.TestCase):
    def contains(self, enclosure, q):
        lo, hi = enclosure.rational()
        self.assertLessEqual(lo, q)
        self.assertLessEqual(q, hi)

    def test_outward_arithmetic(self):
        for x in map(Q, ("-11/3", "-1/7", "1/11", "4/5")):
            p = Interval.point(x)
            self.contains(p.inverse(), 1 / x)
            self.contains(p.divide(3), x / 3)
            for y in map(Q, ("-17/5", "0", "1/3")):
                q = Interval.point(y)
                self.contains(p * q, x * y)
                self.contains(p + -q, x - y)
        with self.assertRaises(Unresolved):
            ZERO.hull(ONE).inverse()
        with self.assertRaises(TypeError):
            Interval.point(0.01)

    def test_roots_and_printing(self):
        self.assertEqual(Interval.root(Q(1, 8), 3), Interval.point(Q(1, 2)))
        for n in (2, 3, 62):
            p = Interval.root(Q(2, 7), n)
            a, b = p.rational()
            self.assertLess(a**n, Q(2, 7))
            self.assertGreater(b**n, Q(2, 7))
            self.assertEqual(p.hi - p.lo, 1)
        for q in (Q(-1, 3), Q(11, 7), Q(-1, 10**25)):
            self.assertLessEqual(Q(measure.decimal(q, upper=False)), q)
            self.assertGreaterEqual(Q(measure.decimal(q, upper=True)), q)

    def test_forward_backward_and_halving(self):
        system = System(T, (X,), (-(X**2),), {"value": X, "inverse": 1 / X})
        values, steps = integrate(system, 0, [ONE], [Q(-1, 2), 0, Q(3, 4)], step=1)
        self.assertGreater(len(steps), 2)
        for t, row in values.items():
            self.contains(row["value"], 1 / (1 + t))
            self.contains(row["inverse"], 1 + t)
        with self.assertRaises(Unresolved):
            integrate(system, 0, [ONE], [1], step=Q(1, 4), max_steps=3)

    def test_nonautonomous_reciprocal(self):
        system = System(T, (X,), (-1 / (1 + T) ** 2,), {"x": X})
        values, _ = integrate(system, 0, (ONE,), [Q(-1, 5), Q(2, 5)], step=Q(1, 20))
        for t, row in values.items():
            self.contains(row["x"], 1 / (1 + t))
        with self.assertRaises(Unresolved):
            integrate(system, -1, [ONE], [0], step=1)

    def test_restrictions(self):
        with self.assertRaises(ValueError):
            System(T, (X,), (sp.sqrt(X),), {})
        for field in ("positive", "nonzero"):
            system = System(T, (X,), (1,), {"x": X}, **{field: (X,)})
            with self.assertRaises(Unresolved):
                integrate(system, 0, [ZERO], [0], step=1)
        with self.assertRaises(ValueError):
            interval(["2", "1"])

    def test_frame_roots(self):
        setup = radial(
            5,
            {"action": {"curvature": "2", "kinetic": "1"}},
            {"norm": "1/2", "slope": "1", "radius": "1", "electric": "1"},
        )
        values, _ = integrate(*setup, [1, Q(101, 100)], step=Q(1, 100))
        lo, hi = values[1]["electric"].rational()
        self.assertLess(lo**3, 2)
        self.assertGreater(hi**3, 2)
        self.assertGreater(values[Q(101, 100)]["clock"].lo, 0)


class Planning(unittest.TestCase):
    def test_touching_is_a_collision(self):
        preds = {"a": {"p": point(0)}, "b": {"p": point(2)}}
        for e, status in [(Q(1), "OVERLAP"), (Q(99, 100), "PLANNED"), (Q(0), "PLANNED")]:
            result = design(preds, {"p": probe("p", e)}, {"": point(0)}, {})
            self.assertEqual(result["status"], status)
            pair = result["pairs"][0]
            scale = str(1 / e) if e else "oo"
            self.assertEqual(pair["all_probes_scale"], [scale, scale])
            if e == 1:
                self.assertEqual(pair["common_outcome"]["readings"], {"p": "1"})

    def test_offset_difference(self):
        ps = {k: probe(k, Q(1, 4), "d") for k in ("p", "q")}
        biases = {"d": Span(-Q(10), Q(10))}
        preds = {"a": {"p": point(0), "q": point(1)}, "b": {"p": point(1), "q": point(0)}}
        result = design(preds, ps, biases, {})
        self.assertTrue(result["optimal_cost"])
        self.assertEqual(result["plan"], {"cost": 2, "probes": ["p", "q"], "scale": "2"})
        self.assertEqual(design(preds, ps, biases, {"p": Q(8)})["cost_floor"], 1)
        self.assertEqual(design(preds, ps, biases, {"p": Q(8), "q": Q(9)})["survivors"], ["a"])
        independent = ps | {"q": replace(ps["q"], group="other")}
        fail = design(preds, independent, biases | {"other": biases["d"]}, {})
        self.assertEqual(fail["status"], "OVERLAP")
        self.assertTrue(fail["pairs"][0]["common_outcome"])

    def test_wide_bounds_do_not_prove_overlap_or_optimality(self):
        ps = {k: probe(k, cost=c) for k, c in (("p", 1), ("q", 3))}
        preds = {
            "a": {"p": Span(Q(-1), Q(1)), "q": point(0)},
            "b": {"p": Span(Q(0), Q(2)), "q": point(1)},
        }
        result = design(preds, ps, {"": point(0)}, {})
        self.assertEqual(result["plan"]["cost"], 3)
        self.assertEqual(result["cost_floor"], 1)
        self.assertFalse(result["optimal_cost"])
        only_p = {"p": ps["p"]}
        for obs, status in (
            ({}, "UNRESOLVED"),
            ({"p": Q(-1)}, "UNRESOLVED"),
            ({"p": Q(4)}, "REJECTED"),
        ):
            self.assertEqual(design(preds, only_p, {"": point(0)}, obs)["status"], status)

    def test_count_cost_and_determinism(self):
        data = measure.load(EXAMPLES / "modes.toml")
        run = measure.experiment(data)
        self.assertEqual(run.report["plan"]["probes"], ["left", "right"])
        self.assertEqual(run.report["cost_floor"], 2)
        data["probes"]["combined"]["cost"] = 1
        self.assertEqual(measure.experiment(data).report["plan"]["probes"], ["combined"])

    def test_enlarged_initial_conditions(self):
        data = lab()
        del data["scan"]
        data["models"]["one"]["parameters"] = {"a": ["99/100", "101/100"]}
        self.assertEqual(measure.experiment(data).report["status"], "RETAINED")
        data["models"]["one"]["parameters"] = {"a": ["0", "2"]}
        self.assertEqual(measure.experiment(data).report["status"], "UNRESOLVED")
        data["outputs"]["z"] = "a/a"
        self.assertIn("failure", measure.experiment(data).report)


class Continuous(unittest.TestCase):
    def test_ties_and_gaps(self):
        a, b = Span(Q(-1), Q(0)), Span(Q(1), Q(2))
        self.assertEqual(scan.diameter([(a, a), (b, Span(Q(0), Q(3)))])[0], 3)
        self.assertEqual(scan.diameter([(a, a), (b, b)])[0], 1)
        self.assertIsNone(scan.diameter([]))

    def test_two_components(self):
        data = lab()
        r = measure.experiment(data).report
        self.assertEqual(r["status"], "ENCLOSED")
        self.assertEqual(len(r["inner"]), 2)
        self.assertEqual(len(r["outer"]), 2)
        self.assertLess(Q(r["outer"][0][1]), 0)
        self.assertGreater(Q(r["outer"][1][0]), 0)
        self.assertLess(Q(r["recommendation"]["bounds"]["z"]["upper"]), 1)
        data["observed"]["z"] = "1"
        run = measure.experiment(data)
        self.assertEqual(len(run.report["outer"]), 1)
        self.assertIsNone(run.report["recommendation"])
        with self.assertRaises(ValueError):
            run.certificate()
        data["observed"]["z"] = "0"
        self.assertEqual(measure.experiment(data).report["status"], "REJECTED")

    def test_inconclusive_or_singular_cells_preserved(self):
        data = lab()
        data["scan"].update(depth=0, plan_depth=0)
        r = measure.experiment(data).report
        self.assertEqual(r["status"], "UNRESOLVED")
        self.assertEqual(r["outer"], [["-2", "2"]])
        self.assertIsNone(r["recommendation"])
        data["outputs"]["z"] = "a/a"
        data["scan"].update(depth=4)
        r = measure.experiment(data).report
        self.assertTrue(any(c["reason"] for c in r["cells"]))
        self.assertTrue(any(Q(lo) <= 0 <= Q(hi) for lo, hi in r["outer"]))
        self.assertIsNone(r["recommendation"])

    def test_shared_bias_updates_next_prediction(self):
        data = lab()
        data["outputs"]["q"] = "0"
        data["bias"] = {"scale": "2"}
        for p in data["probes"].values():
            p.update(instrument="scale", error="1/100")
        report = measure.experiment(data).report
        self.assertLess(Q(report["recommendation"]["bounds"]["z"]["upper"]), Q(1, 8))

    def test_input_errors(self):
        for change in (
            {"interval": ["0", "0"]},
            {"parameter": "x"},
            {"depth": 15},
            {"plan_depth": 9},
        ):
            data = lab()
            data["scan"].update(change)
            with self.assertRaises(ValueError):
                measure.experiment(data)
        for change in (
            {"error": "-1"},
            {"instrument": "typo"},
            {"cost": True},
            {"at": 0.2},
            {"cost": 2},
        ):
            data = lab()
            data.pop("observed")
            data["probes"]["q"].update(change)
            with self.assertRaises(ValueError):
                measure.experiment(data)


class Reports(unittest.TestCase):
    def test_coupling_and_followup(self):
        r = measure.replay(REPORTS / "coupling.json")
        info = r.report["recommendation"]
        self.assertEqual(info["next"], "electric")
        self.assertTrue(info["minimax_certified"])
        self.assertEqual(info["bounds"]["electric"]["upper"], "1/32")
        self.assertEqual(r.certificate(), (EXAMPLES / "coupling.lean").read_text())
        after = measure.experiment(
            measure.with_readings(r.report["input"], ["electric=12661/100000"])
        )
        self.assertEqual(after.report, json.loads((REPORTS / "after.json").read_text()))
        self.assertFalse(after.report["recommendation"]["minimax_certified"])
        self.assertEqual(after.report["outer"], [["507/512", "517/512"]])

    def test_resume_and_replay(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stderr(io.StringIO()),
            redirect_stdout(io.StringIO()),
        ):
            output = Path(d) / "update.json"
            cmd = ["--resume", str(REPORTS / "first.json"), "--json", str(output)]
            self.assertEqual(measure.main(cmd + ["--read", "second=2389/10000", "--bounds"]), 0)
            self.assertEqual(output.read_bytes(), (REPORTS / "retained.json").read_bytes())
            self.assertEqual(measure.main(["--replay", str(output)]), 0)
            self.assertEqual(measure.main(cmd + ["--read", "first=0"]), 1)
            self.assertEqual(measure.main(cmd + ["--read", "typo=0"]), 1)
            saved = json.loads(output.read_text())
            saved["survivors"] = []
            output.write_text(json.dumps(saved))
            self.assertEqual(measure.main(["--replay", str(output)]), 1)
            self.assertEqual(measure.main(["--resume", str(output), "--read", "near=0"]), 1)

    def test_drift_and_negative_controls(self):
        with redirect_stdout(io.StringIO()):
            self.assertEqual(measure.main([str(EXAMPLES / "drift.toml")]), 2)
            self.assertEqual(measure.main([str(EXAMPLES / "exchange.toml"), "--read", "near=0"]), 2)
        data = measure.load(EXAMPLES / "exchange.toml")
        data["models"] = {"pole": {"action": {"gauge": "(1-10*phi)/(1-10*phi)"}}}
        run = measure.experiment(data)
        self.assertEqual(run.report["status"], "UNRESOLVED")
        with self.assertRaises(ValueError):
            run.certificate()
