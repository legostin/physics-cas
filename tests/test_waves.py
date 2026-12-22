"""Finite spatial recovery, conditional identifiability and blind tests."""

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

from physics_cas import lab, waves
from physics_cas.linear_family import Family
from physics_cas.waves_lean import certificate
from physics_cas.waves_models import profile
from physics_cas.waves_structure import action, q, simultaneous
from research.waves_inputs import cases


def scalar():
    return {
        "fields": ["x"],
        "terms": [[0, 0], [1, 0]],
        "dt": "1",
        "error": "0",
        "profiles": {"mode": {"eigenvalue": "1"}, "aux": {"eigenvalue": "2"}},
        "runs": {"a": ["mode", 0, [["1"]], 1], "b": ["aux", 0, [["1"]], 1]},
        "data": {"a": [["-1"]]},
        "budget": 1,
        "tests": {"same": ["mode", 0, ["1"], 2], "other": ["aux", 0, ["1"], 2]},
    }


class Spatial(unittest.TestCase):
    def test_single_mode(self):
        r = waves.study(scalar())
        fit = r["family"]
        self.assertEqual(fit["rank"], 1)
        self.assertEqual(fit["kernel"], [["-1", "1"]])
        self.assertEqual(len(fit["outputs"][0]["minimal"]), 2)
        self.assertEqual(fit["outputs"][0]["ranges"], [None, None])
        self.assertEqual(r["forecasts"]["same"]["bands"], [[["-1", "-1"]]] * 2)
        self.assertEqual(r["forecasts"]["other"]["status"], "unbounded_operator")
        self.assertEqual(r["plan"]["selected"], ["b"])
        self.assertIn("Generated.constraints", certificate(r))

    def test_open_in_order(self):
        r = waves.study(scalar())
        with self.assertRaises(ValueError):
            waves.observe(r, {"observed": {"other": [["-3"], ["5"]]}})
        a = waves.observe(r, {"opened": {"b": [["-3"]]}})
        self.assertEqual(a["family"]["outputs"][0]["representative"], ["0", "2"])
        self.assertEqual(a["forecasts"]["other"]["witness"], [["-3"], ["5"]])
        b = waves.observe(a, {"observed": {"same": [["-1"], ["-1"]]}})
        c = waves.observe(b, {"observed": {"other": [["-3"], ["4"]]}})
        self.assertEqual(c["forecasts"], a["forecasts"])
        self.assertTrue(c["joint_first_steps"]["compatible"])
        self.assertEqual(c["validation"]["other"]["step"], 2)
        for v in (
            {"opened": {}},
            {"observed": b["input"]["observed"]},
            {"data": {}},
            {"observed": {}},
        ):
            with self.assertRaises(ValueError):
                waves.observe(c, v)

    def test_cost_and_wrong_choice(self):
        s = scalar()
        s["runs"]["b"][-1] = 2
        self.assertEqual(waves.study(s)["plan"]["selected"], [])
        with self.assertRaises(ValueError):
            waves.study(s | {"opened": {"b": [["-3"]]}})

    def test_distinct_cost_tie(self):
        s = scalar()
        s["budget"] = 2
        s["runs"]["c"] = ["aux", 0, [["1"]], 2]
        self.assertEqual(waves.study(s)["plan"]["selected"], ["b"])

    def test_joint_contradiction(self):
        s = scalar() | {"budget": 0, "error": "1/10", "terms": [[0, 0]]}
        s["tests"] = {k: ["mode", 0, ["1"], 1] for k in ("left", "right")}
        r = waves.study(s | {"observed": {"left": [["-4/5"]], "right": [["-6/5"]]}})
        self.assertEqual({v["status"] for v in r["validation"].values()}, {"unresolved"})
        self.assertFalse(r["joint_first_steps"]["compatible"])
        self.assertIn(" < 0", certificate(r))

    def test_conflicting_training(self):
        s = scalar()
        s["runs"]["b"][0] = "mode"
        s["data"]["b"] = [["1"]]
        r = waves.audit(waves.study(s))
        self.assertFalse(r["family"]["compatible"])
        self.assertNotIn("structure", r)
        self.assertIn(" < 0", certificate(r))

    def test_symmetric_graph(self):
        s = scalar()
        s["profiles"]["network"] = {"values": ["1", "0"], "operator": [["1", "-1"], ["-1", "1"]]}
        s["tests"] = {"transfer": ["network", 1, ["1"], 3]}
        r = waves.study(s | {"opened": {"b": [["-1"]]}})
        self.assertEqual(r["forecasts"]["transfer"]["witness"], [["0"]] * 3)
        r = waves.study(s | {"opened": {"b": [["-3"]]}})
        self.assertEqual(r["forecasts"]["transfer"]["witness"], [["2"], ["-2"], ["4"]])

    def test_singular_design_no_origin(self):
        rows = [(Q(0), Q(0))]
        f = Family(rows, [[Q(0)]], Q(1), 0)
        self.assertEqual(f.point, [(0, 0)])
        self.assertEqual(f.project((0, 0)), [["0", "0"]])
        self.assertIsNone(f.project((1, 0)))

    def test_sharp_bounds_with_noise(self):
        s = scalar() | {"error": "1/10", "opened": {"b": [["-3"]]}}
        r = waves.study(s)
        self.assertEqual(r["family"]["outputs"][0]["ranges"], [["-3/10", "3/10"], ["9/5", "11/5"]])
        self.assertEqual(r["forecasts"]["other"]["bands"][0], [["-31/10", "-29/10"]])
        self.assertEqual(r["plan"]["trials"][1]["worst_diameter"], "3/5")

    def test_grid_and_cosine(self):
        f = profile({"size": 12, "step": "1/2", "cosine": "-1/2"})
        self.assertEqual(f.space[1], sp.Matrix([[12]]))
        self.assertEqual(f.spatial(2)[1], -72)
        u = profile({"values": ["1", "0", "0", "0"], "step": "1"})
        F, A = u.space
        self.assertEqual(F.cols, 3)
        self.assertEqual(F * A, u.laplacian * F)

    def test_invalid_profiles(self):
        for data in (
            {"step": "1", "size": 5, "cosine": "1/2"},
            {"eigenvalue": "-1"},
            {"values": ["1", "0"], "operator": [["1", "1"], ["0", "0"]]},
            {"step": "1", "values": ["0"] * 4},
            {"step": "0", "values": ["1"] * 4},
        ):
            with self.assertRaises(ValueError):
                profile(data)

    def test_invalid_specs(self):
        for bad in (
            {"error": 0},
            {"dt": "0"},
            {"error": "-1"},
            {"terms": [[1, 0], [1, 0]]},
            {"fields": []},
            {"budget": True},
            {"terms": [[1, -1]]},
            {"tests": {"a": ["mode", 0, ["0"], 1]}},
            {"unexpected": 1},
            {"data": {"a": [[1.2]]}},
            {"runs": {"a": ["mode", 0, [["0"]], 1]}},
        ):
            with self.assertRaises(ValueError):
                waves.study(scalar() | bad)

    def test_two_simultaneous_matrices(self):
        A = sp.Matrix([[1, 0], [0, 2]])
        B = sp.Matrix([[0, 1], [0, 0]])
        X = sp.Matrix([[1, 2], [3, 4]])
        mats = [X * C * X.inv() for C in (A, B)]
        Y = sp.Matrix([[Q(a) for a in row] for row in simultaneous(mats, [A, B])])
        self.assertNotEqual(Y.det(), 0)
        self.assertEqual(mats[0] * Y, Y * A)
        self.assertEqual(mats[1] * Y, Y * B)
        self.assertIsNone(simultaneous([A, B], [A, B.T]))
        self.assertIsNone(simultaneous([A], [sp.zeros(2)]))

    def test_symmetrizer(self):
        self.assertNotIn("mass", action(sp.Matrix([[q, 1], [0, q]])))
        a = action(sp.Matrix([[q, 1], [q, q]]))
        self.assertEqual(len(a["trials"]), 2)
        self.assertEqual(a["trials"][0]["forced_zero_diagonal"], [0, 1])
        self.assertIn("mass", a)

    def test_three_fields(self):
        s = scalar() | {
            "fields": ["p", "m", "y"],
            "terms": [[1, 0]],
            "budget": 0,
            "tests": {},
            "runs": {"a": ["mode", 0, [["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]], 1]},
            "data": {"a": [["0", "0", "0"], ["0", "-1", "0"], ["0", "0", "-2"]]},
        }
        r = waves.study(s)
        self.assertEqual(r["family"]["rank"], 3)
        self.assertEqual(r["structure"]["traces"], [["6", "6"]])
        self.assertEqual(waves.export(r, Q(2))["rates"][-1], "-6*x2")

    def test_audit_without_optimization(self):
        s = scalar() | {"opened": {"b": [["-3"]]}}
        r = waves.study(s)
        with (
            patch("physics_cas.repair_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.passive_rank.maximize", side_effect=AssertionError),
        ):
            self.assertEqual(waves.audit(r), r)
        for path in (
            ("family", "queries", "1,0", "bounds", 0, "proof", 0, "bound"),
            ("plan", "trials", 1, "proofs", 0, "radius"),
            ("forecasts", "same", "bands", 0, 0, 0),
            ("structure", "characteristic"),
            ("family", "outputs", 0, "representative", 1),
        ):
            changed = deepcopy(r)
            v = changed
            for k in path[:-1]:
                v = v[k]
            v[path[-1]] = "99"
            with self.assertRaises(ValueError):
                waves.audit(changed)

    def test_stencil_control(self):
        specs, _ = cases()
        coarse = waves.study(specs["coarse"])
        fine = waves.study(specs["corrected"])
        self.assertFalse(coarse["joint_first_steps"]["compatible"])
        self.assertTrue(fine["joint_first_steps"]["compatible"])
        self.assertEqual(coarse["structure"]["matrices"][2], fine["structure"]["matrices"][3])
        self.assertEqual(fine["structure"]["references"]["truncated"]["excluded_by_trace"], [0])
        self.assertTrue(fine["structure"]["noncommuting"])
        self.assertEqual(fine["structure"]["action"]["minors"], ["2*q + 1/8", "16*q"])

    def test_matched_grids(self):
        specs, _ = cases()
        a = waves.study(specs["corrected"])
        self.assertEqual(len(a["grid_conflicts"]), 3)
        self.assertEqual(a["grid_conflicts"][0]["gap"], "19531/1250000")
        self.assertIn("exact Waves.separate", certificate(a))
        self.assertFalse(waves.study(specs["fit"])["grid_conflicts"])

    def test_rescale_and_filter_unmatched_profiles(self):
        s = scalar()
        s["profiles"]["aux"] = {"step": "1", "values": ["2", "1", "-1", "-2", "-1", "1"]}
        s["runs"]["b"] = ["aux", 3, [["2"]], 1]
        s["data"]["b"] = [["4"]]
        self.assertFalse(waves.study(s)["grid_conflicts"])
        s["data"]["b"] = [["3"]]
        a = waves.study(s)
        self.assertEqual(a["grid_conflicts"][0]["gap"], "1/4")
        s["profiles"]["aux"]["values"][0] = "3"
        self.assertFalse(waves.study(s)["grid_conflicts"])

    def test_command(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            src = Path(__file__).resolve().parents[1] / "examples/waves"
            path = Path(tmp) / "study.json"
            fit = Path(tmp) / "fit.json"
            flow = Path(tmp) / "mode.toml"
            self.assertEqual(waves.main([str(src / "seed.toml"), "--json", str(path)]), 0)
            self.assertEqual(
                waves.main(
                    [
                        "--resume",
                        str(path),
                        "--read",
                        str(src / "next.toml"),
                        "--json",
                        str(fit),
                        "--export",
                        str(flow),
                        "--mode",
                        "3",
                    ]
                ),
                0,
            )
            self.assertEqual(flow.read_text(), (src / "mode.toml").read_text())
            self.assertEqual(waves.main(["--audit", str(fit)]), 0)
            self.assertEqual(waves.main(["--replay", str(fit)]), 0)
            changed = json.loads(fit.read_text())
            changed["family"]["rank"] = 0
            fit.write_text(lab.encode(changed))
            self.assertEqual(waves.main(["--audit", str(fit)]), 1)
            self.assertEqual(waves.main(["--replay", str(fit)]), 1)
