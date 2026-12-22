"""Regression and falsification tests for the cylindrical inverse problem."""

import json
import tempfile
import tomllib
import unittest
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import (
    commands,
    curved,
    jet_identities,
    lab,
    optics,
    tube,
    tube_lean,
    tube_mix,
)
from physics_cas.enclose_family import Band
from physics_cas.tube_models import (
    Y,
    admissibility,
    coefficients,
    density,
    forecast,
    profile,
)

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/tube"


def spec(name="plan"):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def observe(h):
    return tube.study(spec() | {"opened": {"middle": {"Yxy": str(h), "Yxz": str(h)}}})


def singleton(v):
    return Band(Q(v), Q(v))


class TubeTests(unittest.TestCase):
    def test_blind_fit(self):
        r = tube.study(spec())
        self.assertNotIn("validation", r)
        self.assertEqual(r["fits"]["2"]["box"], [["1", "1"], ["-1", "-1"]])
        self.assertEqual(r["plan"]["selected"], "middle")
        pred = r["plan"]["trials"]["middle"]["outer"]
        self.assertEqual(
            pred,
            {
                "scalar": ["1/2"] * 2,
                "electric": ["15/32"] * 2,
                "magnetic": ["32/15"] * 2,
                "lapse": ["5/2"] * 2,
            },
        )
        for name in ("magnetic", "electric", "mixed"):
            result = tube.observe(r, spec(name))
            self.assertEqual(result["plan"], r["plan"])
            v = result["validation"]
            self.assertEqual(
                [k for k, val in v["sectors"].items() if val == "witness"],
                [] if name == "mixed" else [name],
            )
            self.assertEqual(optics.audit(v["optics"]), v["optics"])
        self.assertNotIn("validation", r)
        self.assertEqual(v["mixture"]["electric_fraction"], "11/336")

    def test_axis_branch_and_inverse(self):
        result = observe("2/5")["validation"]["mixture"]
        self.assertEqual(result["electric_fraction"], "325/336")
        self.assertEqual(result["branch"], "plus")
        # A second positive root at y=1/2 need not extend from H(0)=1.
        self.assertEqual(observe("6")["validation"]["mixture"]["status"], "unresolved")
        self.assertEqual(observe("1")["validation"]["mixture"]["status"], "excluded")

    def test_mixed_intervals_contain_realizable_fractions(self):
        for a in map(Q, ("0", "1/13", "1/2", "2/3", "1")):
            for h in map(Q, ("1/7", "19/20", "1", "6/5", "5")):
                w = a * h + (1 - a) / h
                for factor in (Q(1), Q(9, 8)):
                    possible = tube_mix.fractions(
                        Band(w / factor, w * factor), Band(h * h / factor, h * h * factor)
                    )
                    self.assertTrue(any(Band.parse(b).contains(a) for b in possible))

    def test_noise_is_outer_and_equality_is_not_separation(self):
        r = tube.study(spec("noisy"))
        box = list(map(Band.parse, r["fits"]["2"]["box"]))
        pred = r["plan"]["trials"]["middle"]["outer"]
        for x in (box[0].lo, box[0].mid, box[0].hi):
            for z in (box[1].lo, box[1].mid, box[1].hi):
                pt = forecast((singleton(x), singleton(z)), Q(2), Q(2))
                for k, interval in pt.items():
                    self.assertTrue(Band.parse(pred[k]).contains(Q(interval[0])))
        for noise, expected in (("32/15", "unresolved"), ("2", "separated")):
            a = tube.study(spec() | {"points": {"x": ["2", "2", noise]}})
            self.assertEqual(a["plan"]["trials"]["x"]["status"], expected)

    def test_pole_and_limits(self):
        self.assertEqual(tube.study(spec("pole"))["signs"]["failed"], ["D"])
        for b in ("0", "-1/2", "4", "7"):
            self.assertEqual(admissibility((singleton(b), singleton(-Q(b))))["status"], "excluded")
        for b in ("1/7", "39999/10000"):
            self.assertEqual(admissibility((singleton(b), singleton(-Q(b))))["status"], "certified")
        self.assertEqual(admissibility((Band(Q(0), Q(2)), singleton(-1)))["status"], "unresolved")

    def test_missing_information_and_conflict(self):
        r = tube.study(spec() | {"degree": 3})
        self.assertEqual(r["status"], "unresolved")
        self.assertEqual(r["fits"]["3"]["status"], "unbounded")
        with self.assertRaises(ValueError):
            tube.observe(r, spec("magnetic"))
        data = spec()["data"] + [["radius", "1/5", "4", "8"]]
        conflict = tube.study(spec() | {"data": data})
        self.assertEqual(conflict["status"], "excluded")
        self.assertIn("conflict", conflict["fits"]["2"])

    def test_cubic_and_quartic(self):
        r = tube.study(spec("cubic"))
        self.assertEqual(r["fits"]["2"]["status"], "excluded")
        self.assertEqual(r["fits"]["3"]["point"], ["1", "-1", "1/8"])
        with self.assertRaises(ValueError):
            tube.export(r, spec("export_magnetic"))
        f = 1 + Y - Y**2 + Y**4 / 32
        data = [
            ["lapse", str(y), str((f / (1 - Y)).subs(Y, y))]
            for y in map(Q, ("1/5", "2/5", "3/5", "4/5"))
        ]
        r = tube.study(spec() | {"degree": 4, "data": data, "alternative": False})
        self.assertEqual(r["status"], "certified")
        self.assertEqual(r["fits"]["4"]["point"], ["1", "-1", "0", "1/32"])

    def test_alternative_preserves_lapse_and_flux(self):
        r = tube.study(spec())
        f, g = (
            profile(list(map(Q, values)))
            for values in (["1", "-1"], r["alternative"]["coefficients"])
        )
        for y in map(Q, ("0", "1/5", "4/5", "1/2")):
            self.assertEqual((f - g).subs(Y, y), 0)
            self.assertEqual((coefficients(f)[2] - coefficients(g)[2]).subs(Y, y), 0)
        self.assertNotEqual((density(f) - density(g)).subs(Y, Q(1, 2)), 0)
        self.assertIsNone(tube.study(spec() | {"points": {"a": ["4", "2", "1"]}})["alternative"])

    def test_rejected_and_accepted_transfers(self):
        r = tube.study(spec())
        model = tube.export(r, {"sector": "electric"})
        self.assertEqual(curved.experiment(model).report["status"], "SYMBOLIC")
        model["theory"]["gauge"] = "1"
        self.assertEqual(curved.experiment(model).report["status"], "FAILED_IDENTITIES")
        with self.assertRaises(ValueError):
            tube.export(r, {"sector": "mixed"})

    def test_jet_algebra(self):
        f = sp.Function("f")(Y)
        ok = jet_identities.compile_rows(
            [("product", [(f**2).diff(Y), -2 * f * f.diff(Y)])], Y, {f: 1}
        )
        self.assertEqual(len(ok), 1)
        with self.assertRaises(ArithmeticError):
            jet_identities.compile_rows([("bad", [f, f.diff(Y)])], Y, {f: 1})
        for v in (f.diff(Y, 2), sp.sin(f), sp.Symbol("f0")):
            with self.assertRaises(ValueError):
                jet_identities.compile_rows([("bad", [v, -v])], Y, {f: 1})

    def test_input_validation(self):
        for wrong in (
            {"degree": True},
            {"degree": 5},
            {"data": []},
            {"other": []},
            {"points": {"k": ["1", "0", "1"]}},
            {"points": {"k": ["2", "1", "9/10"]}},
            {"data": [["radius", "0", "1", "1"]]},
            {"alternative": 1},
            {"data": [["lapse", "1", "2"]]},
            {"data": [["kinetic", "0", 2.0]]},
            {"data": [["lapse", "0", ["2", "1"]]]},
        ):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                tube.study(spec() | wrong)
        with self.assertRaises(ValueError):
            tube.observe(tube.study(spec()), {"opened": {"inside": {"Yxy": "1", "Yxz": "1"}}})
        with self.assertRaises(ValueError):
            tube.observe(observe("1"), spec("magnetic"))

    def test_self_contained_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "r.json"
            r = tube.study(spec() | spec("mixed"))
            path.write_text(lab.encode(r))
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertIn("Tube.branch", tube_lean.certificate(tube.replay(path)))
            for group, key in (("action", "f"), ("plan", "selected"), ("validation", "squared")):
                tampered = json.loads(lab.encode(r))
                tampered[group][key] = "1"
                path.write_text(lab.encode(tampered))
                self.assertFalse(commands.replay_one(path)["ok"])
