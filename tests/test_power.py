"""Observable power, harmonic phase, rational enclosures and calibration certificates."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import commands, lab, power, workflow
from physics_cas.enclose_family import Band
from physics_cas.power_lean import certificate
from physics_cas.power_models import model, read
from physics_cas.rational_box import Ratio, enclose
from research.power_inputs import (
    ROOT,
    TRIPLE,
    UNITS,
    cases,
    lagrangian,
    phase,
    simulate,
)


def spring(k="2", loss="1"):
    return {
        "engine": "lab",
        "model": lagrangian("x", "", f"(vx^2-{k}*x^2)/2"),
        "loss": [[loss]],
        "port": "x",
        "units": deepcopy(UNITS),
    }


def simple():
    return {
        "models": {"a": spring(), "b": spring("3")},
        "points": {"test": ["meter", "0", "1", "0", 1]},
        "detectors": {"meter": {"gain": ["1", "1"], "offset": ["0", "0"], "mode": "power"}},
        "budget": 1,
    }


class Rational(unittest.TestCase):
    def test_correlated_control_ratios(self):
        x, y = sp.symbols("x y")
        box = (Band(Q(-2), Q(3)), Band(Q(1), Q(2)))
        h = x * y + 10
        f = Ratio.compile(h, h, (x, y))
        self.assertEqual(f.bounds(box), Band(1, 1))
        r = Ratio.compile(x**2 * y - 3 * y + 5, h, (x, y))
        outer = r.bounds(box)
        for i in range(-20, 31):
            for j in range(10, 21):
                self.assertTrue(outer.contains(r.value((Q(i, 10), Q(j, 10)))))

    def test_coarse_poles(self):
        x = sp.Symbol("x")
        box = (Band(Q(-1), Q(1)),)
        f = Ratio.compile(1, x**2 + sp.Rational(1, 4), (x,))
        self.assertIsNone(f.bounds(box))
        self.assertEqual(enclose(f, box, box, 1), Band(Q(4, 5), Q(4)))
        self.assertIsNone(enclose(Ratio.compile(1, x**2, (x,)), box, box, 4))

    def test_interior_is_not_a_corner(self):
        x = sp.Symbol("x")
        b = (Band(Q(0), Q(1)),)
        f = Ratio.compile(x - x * x, sp.S.One, (x,))
        self.assertGreaterEqual(f.bounds(b).hi, Q(1, 4))
        self.assertEqual(f.value((Q(1, 2),)), Q(1, 4))


class Spectral(unittest.TestCase):
    def test_complex_components(self):
        s = simple()
        for mode, a, b in (
            ("power", "1/2", "1/5"),
            ("real", "1/2", "2/5"),
            ("quadrature", "-1/2", "-1/5"),
        ):
            s["detectors"]["meter"]["mode"] = mode
            r = power.study(s)
            for key, target in (("a", a), ("b", b)):
                self.assertEqual(r["forecasts"][key]["test"]["signal"], [target] * 2)

    def test_port_and_sensor(self):
        s = simple()
        s["models"]["a"]["port"] = "2*x"
        r = power.study(s)
        self.assertEqual(r["forecasts"]["a"]["test"]["signal"], ["8"] * 2)
        self.assertEqual(r["models"]["a"]["drive"], ["2"])
        s["models"]["a"]["sensor"] = "x"
        r = power.study(s)
        self.assertFalse(r["models"]["a"]["collocated"])
        self.assertEqual(r["forecasts"]["a"]["test"]["signal"], ["2"] * 2)

    def test_invalid_losses_and_actions(self):
        s = phase(True)["models"]["forward"]
        for loss in ([["1", "1"], ["0", "1"]], [["1", "2"], ["2", "1"]], [["-1", "0"], ["0", "1"]]):
            with self.assertRaises(ValueError):
                model("a", s | {"loss": loss}, {"real"})
        model("a", s | {"loss": [["1", "1"], ["1", "1"]]}, {"power"})
        for expr in ("(-vx^2-x^2)/2", "vx^2/2-x^4", "vx^2/2+x"):
            with self.assertRaises(ValueError):
                model("a", spring() | {"model": lagrangian("x", "", expr)}, {"power"})

    def test_invalid_coupling(self):
        for port in ("1+x", "x^2", "0", "1/x", "vx", "w", "x^2/x"):
            with self.assertRaises(ValueError):
                model("a", spring() | {"port": port}, {"power"})

    def test_units_detector_and_datum_types(self):
        s = simple()
        s["models"]["a"]["units"][0][0] = 1
        with self.assertRaises(ValueError):
            read(s)
        for attrs in ({"gain": ["0", "2"]}, {"offset": ["1", "0"]}, {"mode": "phase"}):
            s = simple()
            s["detectors"]["meter"].update(attrs)
            with self.assertRaises(ValueError):
                read(s)
        for x in ("-1", 1.0, True):
            s = simple()
            s["points"]["test"][2] = x
            with self.assertRaises(ValueError):
                read(s)
        s = simple()
        s["detectors"]["meter"]["mode"] = "quadrature"
        s["points"]["test"][2] = "0"
        with self.assertRaises(ValueError):
            read(s)

    def test_standing_modes(self):
        s = simple() | {"length_over_pi": "3/2"}
        with self.assertRaises(ValueError):
            read(s)
        s["points"]["test"][1] = 3
        self.assertEqual(read(s).points["test"][1], 4)
        s["points"]["test"][1] = 0
        with self.assertRaises(ValueError):
            read(s)

    def test_hidden_resonance(self):
        s = simple()
        s["models"]["a"].update(
            model=lagrangian("x y", "", "(vx^2+vy^2-2*x^2-y^2)/2"), loss=[["1", "0"], ["0", "0"]]
        )
        r = power.study(s)
        self.assertEqual(r["poles"], {"test": ["a"]})
        self.assertFalse(r["plan"]["selected"])
        with self.assertRaises(ValueError):
            power.study(s | {"data": {"test": "1/2"}})

    def test_obstruction_on_fixed_models(self):
        s = simple() | {"slices": ["0"]}
        r = power.study(s)
        self.assertEqual(r["structure"]["a|b"]["power"]["slices"]["0"]["count"], 5)
        self.assertIn("Fin 5", certificate(r))
        s["models"]["b"] = spring() | {"port": "2*x"}
        self.assertEqual(
            power.study(s)["structure"]["a|b"]["power"]["slices"]["0"]["status"], "unresolved"
        )

    def test_variable_renaming(self):
        s = simple() | {"slices": ["0"]}
        for m in s["models"].values():
            m.update(model=lagrangian("x", "x0", "(vx^2-x0*x^2)/2"), bounds={"x0": ["1", "3"]})
        r = power.study(s)
        row = r["structure"]["a|b"]["power"]
        self.assertFalse(row["identity"])
        self.assertEqual(row["variables"], {"x0": "a.x0", "x1": "b.x0"})
        self.assertEqual(row["slices"]["0"]["status"], "unresolved")
        self.assertFalse(r["plan"]["selected"])

    def test_unresolved_is_not_exclusion(self):
        s = cases()[0]["plan"] | {"depth": 0}
        r = power.audit(power.study(s))
        self.assertFalse(r["plan"]["separated"])
        self.assertTrue(
            any(t["pairs"]["axion|gravity"]["status"] == "unresolved" for t in r["plan"]["trials"])
        )

    def test_condition_on_initial_data(self):
        s = simple()
        s["data"] = {"test": "1/2"}
        r = power.study(s)
        self.assertEqual(r["plan"]["active"], ["a"])
        self.assertEqual(r["training"]["b"]["status"], "excluded")
        self.assertFalse(r["plan"]["selected"])

    def test_error_bands_touch(self):
        s = simple()
        s["points"]["test"][3] = "3/20"
        r = power.study(s)
        self.assertEqual(r["plan"]["trials"][1]["pairs"]["a|b"]["common"], {"test": "7/20"})
        self.assertEqual(r["plan"]["selected"], [])

    def test_cross_phase(self):
        s = phase(True)
        r = power.study(s)
        self.assertTrue(r["structure"]["backward|forward"]["power"]["identity"])
        self.assertFalse(r["structure"]["backward|forward"]["real"]["identity"])
        self.assertEqual(r["plan"]["selected"], ["phase"])
        self.assertFalse(power.study(s | {"budget": 1})["plan"]["selected"])

    def test_no_sign_loss_by_squaring(self):
        s = phase(True)["models"]["forward"]
        s.update(
            model=lagrangian("x y", "g", "(vx^2+vy^2-3*x^2-3*y^2)/2-x*y+g*y*vx"),
            squared=["g"],
            bounds={"g": ["0", "1"]},
        )
        model("a", s, {"power"})
        with self.assertRaises(ValueError):
            model("a", s, {"real"})


class Reproducibility(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.studies, _ = cases()
        cls.plan = power.study(cls.studies["plan"])

    def test_two_directions(self):
        self.assertEqual(self.plan["plan"]["selected"], TRIPLE)
        for key, target in (("opened", "gravity"), ("reverse", "axion")):
            r = power.observe(self.plan, {"opened": self.studies[key]["opened"]})
            self.assertEqual(self.plan["plan"], r["plan"])
            for name, rec in r["validation"].items():
                self.assertEqual(rec["status"], "witness" if name == target else "excluded")
        self.assertNotIn("opened", self.plan["input"])

    def test_contrast_removes_offset(self):
        item = self.plan["contrasts"]["axion|gravity"]
        self.assertEqual(item["weights"], {"blue": 5, "low": -4, "red": -1})
        self.assertEqual(item["noise"], "1")
        for kind, i in (("axion", 0), ("gravity", 1)):
            for gain, offset in ((Q(1, 2), -1000), (Q(500), 100000)):
                oriented = 0
                for key, v in item["weights"].items():
                    z = self.plan["input"]["points"][key][2]
                    y = gain * simulate(kind, z) + offset
                    oriented += (-1) ** i * v * y - abs(v) * Q(1, 10)
                self.assertGreaterEqual(oriented, Q(item["margins"][i]))
                self.assertGreater(oriented, 0)
        self.assertIn("ScaleLaw.segment", certificate(self.plan))

    def test_same_detector_required_for_contrast(self):
        self.assertFalse(power.study(self.studies["split"])["contrasts"])
        self.assertFalse(power.study(self.studies["phase"])["contrasts"])

    def test_reject_out_of_plan(self):
        for args in ({"opened": {}}, {"opened": {"cone": "0"}}, {"data": {"red": "0"}}):
            with self.assertRaises(ValueError):
                power.observe(self.plan, args)

    def test_forcing_at_center(self):
        for z in ("1/4", "7/10", "3/2", "1"):
            for kind in ("gravity", "axion"):
                s = deepcopy(self.studies["plan"]["models"][kind])
                if kind == "axion":
                    s["bounds"] = {"g": ["1/16"] * 2, "m": ["1/16"] * 2}
                spec = simple()
                spec["models"]["a"] = s
                spec["points"]["test"] = ["meter", "1", z, "0", 1]
                r = power.study(spec)
                self.assertEqual(
                    r["forecasts"]["a"]["test"]["signal"], [str(simulate(kind, z))] * 2
                )

    def test_audit_without_optimization(self):
        with patch("physics_cas.response_extend.maximize", side_effect=AssertionError):
            self.assertEqual(power.audit(self.plan), self.plan)
        for k in range(4):
            bad = deepcopy(self.plan)
            plan = bad["plan"]
            cover = plan["trials"][plan["choice"]]["pairs"]["axion|gravity"]["cover"]
            if k == 0:
                cover["children"][0]["dual"] = {}
            elif k == 1:
                cover["cut"] = 1
            elif k == 2:
                plan["trials"][1]["pairs"]["axion|gravity"]["parameters"][0] = "-10"
            else:
                bad["structure"]["axion|gravity"]["power"]["slices"]["1"]["count"] = 3
            with self.assertRaises(ValueError):
                power.audit(bad)

    def test_workflow(self):
        p = ROOT / "workflow/power.toml"
        r = workflow.run(p, through="plan")
        self.assertEqual(r["results"]["plan"], self.plan)
        self.assertEqual(
            workflow.run(p, prior=r), workflow.replay(ROOT.parent / "reports/workflow/power.json")
        )
        r["steps"][-1]["via"] = "replay"
        with self.assertRaises(ValueError):
            workflow.study(r["steps"])

    def test_cli_lifecycle(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            out = Path(d) / "plan.json"
            src = ROOT / "power"
            self.assertEqual(power.main([str(src / "plan.toml"), "--json", str(out)]), 0)
            self.assertEqual(out.read_text(), lab.encode(self.plan))
            opened = Path(d) / "opened.json"
            self.assertEqual(
                power.main(
                    ["--resume", str(out), "--read", str(src / "read.toml"), "--json", str(opened)]
                ),
                0,
            )
            self.assertTrue(commands.replay_one(opened)["ok"])
            self.assertEqual(power.main(["--audit", str(opened)]), 0)
            content = json.loads(opened.read_text())
            content["plan"]["selected"] = []
            opened.write_text(json.dumps(content))
            self.assertFalse(commands.replay_one(opened)["ok"])
            self.assertEqual(power.main(["--audit", str(opened)]), 1)
