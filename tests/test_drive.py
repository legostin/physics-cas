"""Driven response, blind reconstruction, robust obstructions and pre-registered tests."""

import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import drive
from physics_cas.drive_fit import response
from physics_cas.drive_inverse import primitive, synthesize
from physics_cas.drive_models import Action, action, read
from research.drive_inputs import EXAMPLES, excite


def fixture(name):
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text())


def pair():
    return {
        "samples": 2,
        "channels": ["one", "two"],
        "error": "0",
        "budget": 2,
        "runs": [["push", "same", ["1", "0"], 1]],
        "monitors": [["ref", "same", 1, 1]],
        "models": [
            Action(label, sp.eye(2), k, sp.eye(2), Q(1)).input()
            for label, k in [("plain", sp.zeros(2)), ("other", sp.diag(2, -2))]
        ],
    }


class DriveTests(unittest.TestCase):
    def test_threshold_and_touching_midpoint(self):
        s = pair()
        p = drive.study(s)["plan"]
        self.assertEqual(p["selected"], ["push", "ref"])
        self.assertEqual(p["threshold"], "1/2")
        self.assertTrue(p["guaranteed"])
        self.assertEqual(p["trials"][0]["pairs"][0]["threshold"], "0")
        s.update(error="1/2", data={"push": [["1", "0"], ["1/2", "0"]], "ref": "-1/2"})
        opened = drive.audit(drive.study(s))
        self.assertFalse(opened["plan"]["guaranteed"])
        for f in opened["fits"].values():
            self.assertTrue(f["compatible"])
            self.assertEqual(f["error"], "1/2")
        s["error"] = "0.4999"
        self.assertTrue(all(not v["compatible"] for v in drive.study(s)["fits"].values()))

    def test_no_strength_or_budget(self):
        self.assertEqual(drive.study(pair() | {"strength": "0"})["plan"]["threshold"], "0")
        self.assertIsNone(drive.study(pair() | {"budget": 0})["plan"])
        self.assertEqual(drive.study(pair() | {"budget": 1})["plan"]["selected"], ["push"])

    def test_repeated_and_independent_excitation(self):
        s = pair()
        del s["monitors"]
        s["runs"].append(["other", "same", ["0", "1"], 1])
        self.assertEqual(drive.study(s)["plan"]["threshold"], "1")
        s["runs"][1][1] = "different"
        self.assertEqual(drive.study(s)["plan"]["threshold"], "0")

    def test_full_transfer_vs_scalar_ambiguity(self):
        r = drive.study(fixture("plan") | {"budget": 0, "samples": 2, "monitors": []})[
            "equivalence"
        ]
        self.assertEqual(r["representatives"], ["direct", "hidden1", "hidden2"])
        self.assertEqual(
            [p["kind"] for p in r["pairs"]], ["equal"] + 4 * ["distinct"] + ["proportional"]
        )

    def test_equivalence_checks_beyond_measurement_horizon(self):
        s = pair()
        s["models"][1] = Action(
            "other", sp.eye(3), sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]), sp.eye(3)[:2, :], Q(1)
        ).input()
        r = drive.study(s)
        self.assertEqual(r["equivalence"]["pairs"][0]["order"], 2)
        self.assertEqual(r["plan"]["threshold"], "0")

    def test_conjugate_forcing_reciprocal_dense_mass(self):
        m = Action(
            "dense",
            sp.Matrix([[3, 1, 0], [1, 2, 1], [0, 1, 4]]),
            sp.diag(-1, 0, 1),
            sp.Matrix([[1, 0, 1], [0, 2, 0]]),
            Q(2, 3),
        )
        s = fixture("training")
        s["runs"][0][2] = ["-3", "2"]
        p = read(s)
        pulse = [Q(2), Q(-4), Q(1, 7)] + [Q(0)] * 7
        expected = excite(m, s, pulse)["pushE"]
        actual = response(p, m.moments(10), p.devices[0])
        self.assertEqual(
            sp.Matrix(actual) * sp.Matrix(pulse), sp.Matrix([Q(t) for row in expected for t in row])
        )
        self.assertTrue(all(h == h.T for h in m.moments(10)))

    def test_unassisted_synthesis(self):
        a = drive.audit(drive.study(fixture("training")))
        item = a["inverse"]["shared"]
        self.assertEqual((item["status"], item["degree"]), ("unique", 4))
        self.assertEqual([r["fit"]["error"] for r in item["actions"]], ["0", "0"])
        self.assertEqual(drive.design_input(a, fixture("options")), fixture("plan"))
        self.assertEqual(tomllib.loads(drive.serialize(a["input"])), a["input"])
        with self.assertRaises(ValueError):
            drive.design_input(a, fixture("opened"))

    def test_delays_direction_rank_and_extra_runs(self):
        s = fixture("training")
        s["runs"][1][1] = "fresh"
        self.assertEqual(drive.study(s)["inverse"]["fresh"]["status"], "directions")
        s["runs"][1][1] = "shared"
        s["data"]["pushG"][0][1] = "1"
        self.assertEqual(drive.study(s)["inverse"]["shared"]["status"], "delay")
        s = fixture("training")
        s["runs"].append(["again", "shared", ["0", "1"], 1])
        s["data"]["again"] = s["data"]["pushE"]
        self.assertEqual(drive.study(s)["inverse"]["shared"]["status"], "inconsistent")

    def test_noise_floor_and_equality(self):
        s = fixture("noisy")
        a = drive.study(s)
        self.assertTrue(a["visible"]["excluded"])
        self.assertEqual(a["inverse"]["shared"]["status"], "uncalibrated")
        self.assertTrue(all(x["compatible"] for x in a["fits"].values()))
        self.assertFalse(drive.study(s | {"error": a["visible"]["lower"]})["visible"]["excluded"])

    def test_early_termination(self):
        self.assertEqual(primitive([sp.eye(2)])[0]["status"], "short")
        self.assertEqual(primitive([sp.eye(2)] * 4)[0]["degree"], 0)
        self.assertEqual(
            primitive([sp.eye(2), sp.diag(1, 2), sp.diag(0, 1), sp.diag(0, 1)])[0]["status"],
            "ambiguous",
        )
        with self.assertRaises(ValueError):
            drive.certificate(drive.study(fixture("two")))

    def test_three_channels_non_square_residue(self):
        a = sp.diag(1, 2, -1)
        v = sp.Matrix([1, -1, 2])
        k = a.row_join(v).col_join(v.T.row_join(sp.Matrix([[6]])))
        model = Action("truth", sp.diag(1, 1, 1, 2), k, sp.eye(4)[:3, :], Q(1, 2))
        spec = {
            "channels": ["x", "y", "z"],
            "samples": 11,
            "error": "0",
            "runs": [
                [c, "same", list(map(str, r)), 1]
                for c, r in zip("xyz", sp.eye(3).tolist(), strict=True)
            ],
        }
        spec["data"] = excite(model, spec, [Q(1)] + [Q(-2), Q(0)] * 5)
        a = drive.audit(drive.study(spec))["inverse"]["same"]
        self.assertEqual(len(a["actions"]), 1)
        m = action(a["actions"][0]["model"], 3)
        self.assertNotEqual(m.mass[3, 3], 1)
        self.assertEqual(m.moments(18), model.moments(18))

    def test_quartic_reports_unexamined_real_roots(self):
        i = sp.eye(2)
        r, models = synthesize([i, sp.zeros(2), sp.diag(0, 1), sp.zeros(2), i])
        self.assertEqual(r["other_real_roots"], 2)
        self.assertEqual(len(models), 2)

    def test_input_guards(self):
        for edit in (
            {"strength": "-1"},
            {"error": 0.2},
            {"channels": ["a", "a"]},
            {"samples": True},
            {"filters": {"one": ["0", "0", "1"]}},
            {"monitors": [["ref", "absent", 0, 1]]},
            {"data": {"push": [["1", "0"]]}},
            {"runs": [["x", "g", ["0", "0"], 1]]},
        ):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                read(pair() | edit)
        for key, value in (
            ("mass", [["1", "2"], ["2", "1"]]),
            ("ports", [["1", "2"], ["2", "4"]]),
            ("stiffness", [["0", "1"], ["0", "0"]]),
            ("lag", "0"),
        ):
            s = pair()
            s["models"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                read(s)

    def test_reopen_preserves_plan(self):
        r = drive.study(pair())
        o = drive.observe(r, {"push": [["1", "0"], ["0", "0"]]})
        self.assertNotIn("data", r["input"])
        self.assertEqual(o["plan"], r["plan"])
        with self.assertRaises(ValueError):
            drive.observe(o, o["input"]["data"])
        self.assertFalse(drive.observe(o, {"ref": "0"})["fits"]["other"]["compatible"])

    def test_certificate_only_audit_and_tampering(self):
        a = drive.study(fixture("noisy"))
        b = drive.study(pair())
        with (
            patch("physics_cas.drive_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.passive_rank.maximize", side_effect=AssertionError),
        ):
            for r in (a, b):
                self.assertEqual(drive.audit(r), r)
        for key in ("point", "dual", "weights"):
            copy = deepcopy(b)
            copy["plan"]["proofs"][-1][key] = [] if key != "weights" else {}
            with self.assertRaises(ValueError):
                drive.audit(copy)
        a["visible"]["lower"] = "1"
        with self.assertRaises(ValueError):
            drive.audit(a)

    def test_cli(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            src = Path(tmp) / "s.toml"
            dest = Path(tmp) / "out.json"
            src.write_text(drive.serialize(pair()))
            self.assertEqual(drive.main([str(src), "--json", str(dest)]), 0)
            for flag in ("--replay", "--audit"):
                self.assertEqual(drive.main([flag, str(dest)]), 0)
            report = json.loads(dest.read_text())
            report["plan"]["threshold"] = "2"
            dest.write_text(json.dumps(report))
            for flag in ("--replay", "--audit"):
                self.assertEqual(drive.main([flag, str(dest)]), 1)
            with self.assertRaises(SystemExit):
                drive.main(["--resume", str(dest)])
