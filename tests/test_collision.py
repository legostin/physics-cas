"""Regression and falsification tests for the timing inverse problem."""

import contextlib
import io
import json
import tempfile
import tomllib
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import collision, collision_lean, commands, hidden, workflow
from physics_cas.collision_series import factor, fields, moment, propagate, read, unpack
from physics_cas.hidden_space import discover
from physics_cas.uplift_system import dot
from research.collision_checks import LEAN, ROOT, verify_signal

EXAMPLES = ROOT / "examples/collision"
REPORTS = ROOT / "reports/collision"


def saved(name):
    return json.loads((REPORTS / (name + ".json")).read_text())


def spec(name):
    return tomllib.loads((EXAMPLES / (name + ".toml")).read_text())


class Pulses(unittest.TestCase):
    def test_components(self):
        for m in range(1, 4):
            p = tuple(sp.Rational(i - 5, 7) for i in range(6 * m))
            _, *args = read(unpack(p) | {"power": 2}, m)
            self.assertEqual(fields(*args), p)

    def test_exact_moments(self):
        t = sp.Symbol("t")
        for j in range(2, 6):
            self.assertEqual(sp.integrate((4 * t * (1 - t)) ** (5 * j), (t, 0, 1)), moment(j))

    def test_empty(self):
        result = collision.study({"hidden": {"fields": 1, "degree": 4}})
        self.assertEqual(result["status"], "identified")
        self.assertEqual(result["deformation"], "0")

    def test_vacuum(self):
        for m, d, n in ((2, 8, 3), (3, 6, 0)):
            result = collision.study({"hidden": {"fields": m, "degree": d}, "strategy": "vacuum"})
            self.assertEqual(result["vacuum_rank"], n)
            self.assertEqual(len(result["plan"]), n)
            self.assertEqual(result["status"], "open" if n else "blind")

    def test_strategy(self):
        model = {"hidden": {"fields": 2, "degree": 8}}
        slow = collision.study(model)
        fast = collision.study(model | {"strategy": "low_power"})
        self.assertEqual([p["pulse"]["power"] for p in slow["plan"]], [6] * 3)
        self.assertEqual([p["pulse"]["power"] for p in fast["plan"]], [2] * 3)
        actual = hidden.study(model["hidden"] | {"fixed": {"0": "1", "1": "2", "2": "-3"}})
        self.assertEqual(collision.simulate(slow, actual)["offset"], ["1", "2", "-3"])

    def test_vacuum_degree_ten(self):
        s = discover({"fields": 2, "terms": ["x11*(x11*x22-x12^2-y11*y22+y12^2)^2"]})
        plan, _ = collision.schedule(s, [0], [(sp.S.One,)], "vacuum", sp.S.One)
        p = plan[0]
        self.assertEqual(p["pulse"]["power"], 8)
        out = propagate(s, (1,), p["pulse"])["right"]["delay"]
        self.assertEqual(out["6"], "0")
        self.assertEqual(
            sp.Rational(out["8"]), sp.Rational(p["factor"]) * sp.Rational(p["weights"][0])
        )

    def test_dependent_restriction(self):
        term = "(x11*x22-x12^2-y11*y22+y12^2)^2"
        model = {"fields": 3, "terms": [term, term + "+p^2"]}
        result = collision.study({"hidden": model})
        self.assertEqual(result["vacuum_kernel"], [["-1", "1"]])
        self.assertEqual([p["pulse"]["power"] for p in result["plan"]], [6, 2])

    def test_nonparallel_cascade(self):
        s = discover(spec("mixed"))
        pulse = {
            "power": 4,
            "electric": ["1/3", "1/5", "0"],
            "magnetic": ["0", "1", "1"],
            "right": ["0", "1", "1", "-1", "1", "0"],
            "left": ["2", "1", "1", "0", "0", "-1"],
        }
        k, d, h, a, b = read(pulse, 3)
        x = fields(d, h, a, b)
        w = (sp.Rational(2, 3), sp.Integer(-1))
        out = propagate(s, w, pulse)
        c = collision.quartic(s, w, x)
        self.assertNotEqual(c, 0)
        for name, side in (("right", a), ("left", b)):
            self.assertEqual(
                sp.Rational(out[name]["delay"]["4"]) / factor(k, side), c + dot(s.row(x, 6), w)
            )
            self.assertEqual(sp.Rational(out[name]["fluence"]), moment(2) * dot(side, side))

    def test_axial_correction(self):
        data = saved("controls")
        for k in (0, 1, 2):
            row = data["models"][str(k)]
            self.assertEqual(verify_signal(data["probe"], row["signal"], k), row["sixth"])
            self.assertEqual(sp.Rational(row["sixth"]["total"]) > 0, k > 1)
            self.assertGreater(sp.Rational(row["signal"]["right"]["delay"]["2"]), 0)

    def test_higher_order_residual(self):
        # Both fitted coefficients are fixed. Check that a held-out sixth-order timing
        # is accepted and a displaced one produces a contradiction.
        result = saved("corrected")
        p = spec("forecast")["forecast"][0]
        s = discover(spec("mixed"))
        delay = propagate(s, (1, 2), p)["right"]["delay"]["6"]
        for value, status in ((delay, "identified"), ("0", "conflict")):
            obs = collision.observe(result, {"readings": [{"pulse": p, "delay": value}]})
            self.assertEqual(obs["status"], status)


class Protocol(unittest.TestCase):
    def test_wrong_order(self):
        r = saved("orders")
        with self.assertRaisesRegex(ValueError, "меньшие"):
            collision.observe(r, {"readings": [saved("corrected")["input"]["readings"][1]]})

    def test_partial(self):
        r = saved("orders")
        a, b = spec("timings")["values"]
        z = collision.observe(r, {"values": [a]})
        self.assertEqual(z["plan"], r["plan"][1:])
        self.assertEqual(collision.observe(z, {"values": [b]}), saved("corrected"))

    def test_forecast_requires_fit(self):
        with self.assertRaisesRegex(ValueError, "определённый"):
            collision.observe(saved("orders"), spec("forecast"))

    def test_flip_strategy(self):
        self.assertEqual(collision.observe(saved("vacuum"), spec("switch")), saved("design"))

    def test_blindness(self):
        r = collision.observe(
            saved("vacuum"),
            {
                "readings": [
                    {"pulse": saved("controls")["probe"] | {"electric": ["0"] * 3}, "delay": "1"}
                ]
            },
        )
        self.assertEqual(r["status"], "conflict")

    def test_invalid(self):
        for opts in (
            {"strategy": "any"},
            {"step": "0"},
            {"step": 1},
            {"forecast": 1},
            {"values": []},
            {"hidden": {}},
            {"readings": [{}]},
        ):
            with self.subTest(opts=opts), self.assertRaises((ValueError, KeyError)):
                collision.observe(saved("orders"), opts)

    def test_shape(self):
        p = saved("design")["plan"][0]["pulse"]
        for change in (
            {"left": ["0"] * 6},
            {"power": 2.0},
            {"power": 10},
            {"electric": ["1"]},
            {"right": [1] * 6},
            {"foo": "x"},
        ):
            with self.assertRaises(ValueError):
                read(p | change, 3)

    def test_mismatch(self):
        with self.assertRaises(ValueError):
            collision.simulate(saved("design"), hidden.study({"fields": 2, "degree": 6}))

    def test_export(self):
        self.assertEqual(collision.recover(saved("fit")), saved("transfer"))
        with self.assertRaises(ValueError):
            collision.recover(saved("design"))

    def test_audit(self):
        r = saved("corrected")
        r["calibration"][1]["cascade"] = "0"
        with self.assertRaises(ValueError):
            collision.audit(r)
        with self.assertRaises(ValueError):
            collision_lean.certificate(r)

    def test_workflow(self):
        self.assertEqual(
            workflow.replay(ROOT / "reports/workflow/collision.json")["results"]["test"],
            saved("test"),
        )

    def test_proofs(self):
        for name in LEAN:
            self.assertEqual(
                collision_lean.certificate(saved(name)), (EXAMPLES / (name + ".lean")).read_text()
            )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            first = Path(tmp) / "plan.json"
            last = Path(tmp) / "fit.json"
            self.assertEqual(
                collision.main([str(EXAMPLES / "infer.toml"), "--json", str(first)]), 0
            )
            self.assertEqual(
                collision.main(
                    [
                        "--resume",
                        str(first),
                        "--read",
                        str(EXAMPLES / "timings.toml"),
                        "--json",
                        str(last),
                    ]
                ),
                0,
            )
            self.assertEqual(collision.replay(last)["offset"], ["1", "2"])
            self.assertTrue(commands.replay_one(last)["ok"])
