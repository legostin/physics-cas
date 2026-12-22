"""A dense knot formulation independent of the profile separation oracle."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from random import Random
from unittest.mock import patch

from physics_cas import profile
from physics_cas.cone import maximize
from physics_cas.profile_models import read
from research.profile_checks import OPEN
from research.profile_examples import examples, scalar
from research.profile_inputs import EXAMPLES, ROOT, catalog
from research.profile_survey import record


def dense(p, shape):
    # Nonnegative unknowns are a calibration in [0,2], the tolerance,
    # and an independent ordinate at every left and right endpoint.
    power = shape if type(shape) is int else 1
    xs = sorted({v**power for r in p.data for v in r.x})
    faces = []

    def add(c, t, values, rhs):
        faces.append(((c, t, *(values.get(x, 0) for x in xs)), rhs))

    add(1, 0, {}, 2)
    for row in p.data:
        l, h = row.y
        (a,) = row.coeff
        (b,) = row.upper
        add(-a, -row.weight, {row.x[1] ** power: -1}, -l)
        add(b, -row.weight, {row.x[0] ** power: 1}, h)
        add(b - a, -2 * row.weight, {}, h - l)
    for i, x in enumerate(xs):
        if shape == "zero":
            add(0, 0, {x: 1}, 0)
        if not i:
            continue
        y = xs[i - 1]
        z = xs[i - 2] if i > 1 else Q(0)
        add(0, 0, {y: 1, x: -1}, 0)
        if shape in ("zero", "rising"):
            continue
        slope = {z: x - y, y: z - x, x: y - z}
        add(0, 0, slope, 0)
        if shape == "linear":
            add(0, 0, {x: -v for x, v in slope.items()}, 0)
    rows, bounds = zip(*faces, strict=True)
    sol = maximize(list(zip(*rows, strict=True)), bounds, [0, -1] + [0] * len(xs))
    return str(-sol.value) if sol.feasible else None


def basic():
    return {
        "data": [["a", "1", "1", "1"], ["b", "3", "2", "1"]],
        "shapes": ["zero", "linear", 1, 2, "rising"],
        "tests": [["c", "2", "?", "0"]],
    }


class ProfileTests(unittest.TestCase):
    def test_dense_comparison(self):
        rng = Random(133)
        for _ in range(12):
            s = basic()
            s["bounds"] = {"m": ["0", "2"]}
            s["data"] = []
            s["tests"] = []
            for i in range(4):
                l = rng.randint(-2, 7)
                x = rng.randint(1, 4)

                def coeff():
                    return {"m": str(rng.randint(-2, 2))}

                s["data"].append(
                    [
                        f"a{i}",
                        [str(x), str(x + rng.randint(0, 2))],
                        [str(l), str(l + rng.randint(0, 3))],
                        str(rng.randint(0, 2)),
                        coeff(),
                        coeff(),
                    ]
                )
            p = read(s)
            r = profile.audit(profile.study(s))
            for k in s["shapes"]:
                self.assertEqual(r["models"][str(k)]["train"]["value"], dense(p, k), (s, k))

    def test_chord_and_endpoints(self):
        r = profile.audit(profile.study(basic()))["models"]
        self.assertEqual(r["1"]["predictions"][0]["range"], ["3/2", "2"])
        self.assertEqual(r["2"]["predictions"][0]["range"], ["11/8", "2"])
        self.assertEqual(r["rising"]["predictions"][0]["range"], ["1", "2"])
        self.assertEqual(r["linear"]["train"]["value"], "1/4")
        self.assertEqual(r["zero"]["train"]["value"], "2")
        self.assertEqual(r["linear"]["predictions"], [])
        self.assertIn("Profile.chord", profile.certificate(profile.study(basic())))

    def test_extrapolation(self):
        s = basic() | {"data": [["a", "1", "2", "0"]], "tests": [["c", ["3", "4"], "?", "0"]]}
        models = profile.study(s)["models"]
        self.assertEqual(models["linear"]["predictions"][0]["range"], ["6", "8"])
        self.assertEqual(models["1"]["predictions"][0]["range"], ["2", "8"])
        self.assertEqual(models["rising"]["predictions"][0]["range"], ["2", None])
        self.assertIsNone(models["zero"]["train"]["value"])

    def test_joint_disjoint(self):
        s = basic() | {"tests": [["c", "2", "3/2", "0"], ["d", "2", "2", "0"]]}
        r = profile.audit(profile.study(s))["models"]["1"]
        self.assertTrue(all(row["overlap"] for row in r["predictions"]))
        self.assertFalse(r["compatible"])
        self.assertIsNone(r["joint"]["value"])
        self.assertEqual(set(r["joint"]["support"]), {"c", "d"})

    def test_tolerance(self):
        s = basic() | {"extra": "1/4"}
        m = profile.study(s)["models"]["linear"]
        self.assertTrue(m["active"])
        self.assertEqual(m["predictions"][0]["range"], ["3/2", "3/2"])

    def test_box_and_span(self):
        s = {
            "bounds": {"c": "1"},
            "shapes": [1],
            "data": [["a", ["1", "3"], "2", "1", {}, {"c": "1"}]],
        }
        r = profile.audit(profile.study(s))["models"]["1"]
        self.assertEqual(r["train"]["value"], "1/2")
        self.assertIn(["span", 0], [c for c, _ in r["train"]["proof"]["dual"]])
        s["data"] = [["a", ["1", "3"], "2", "0"], ["b", "2", "1", "0"]]
        self.assertFalse(profile.study(s)["models"]["1"]["active"])
        s["data"][0][1][1] = "4"
        self.assertEqual(
            profile.study(s)["models"]["1"]["train"]["profile"]["positions"], ["4", "2"]
        )

    def test_negative_readout_and_joint_calibration(self):
        s = {
            "shapes": ["zero"],
            "bounds": {"b": ["-3", "1"]},
            "limits": [[{"b": "1"}, "-2"]],
            "data": [["a", "1", "0", "0"]],
            "tests": [["c", "2", "?", "0", {"b": "1"}]],
        }
        self.assertEqual(
            profile.study(s)["models"]["zero"]["predictions"][0]["range"], ["-3", "-2"]
        )
        s["limits"][0][1] = "-4"
        self.assertIsNone(profile.audit(profile.study(s))["models"]["zero"]["train"]["value"])

    def test_no_solver_replay(self):
        r = profile.study(scalar())
        g = catalog()["NGC3109"]
        saved = record(g)
        with (
            patch("physics_cas.profile_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.profile_sources.resolve.study", side_effect=AssertionError),
        ):
            self.assertEqual(profile.audit(r), r)
            self.assertEqual(record(g, saved), saved)
        r["sources"]["u1"]["effects"]["composition"]["prior"]["range"][0] = "0"
        with self.assertRaises(ValueError):
            profile.audit(r)

    def test_changed_proofs(self):
        r = profile.study(basic())
        for key in ("point", "dual", "profile", "limits", "support", "chord"):
            bad = deepcopy(r)
            pred = bad["models"]["1"]["predictions"][0]
            low = pred["limits"][0]
            if key == "dual":
                low["proof"]["dual"][0][1] = "1/12"
            elif key == "point":
                low["proof"]["point"][0] = "0"
            elif key == "chord":
                low["proof"]["dual"][0][0] = ["line", 2, 1, 0]
            elif key == "profile":
                low["profile"]["positions"][0] = "0"
            elif key == "support":
                low["support"] = []
            else:
                pred["limits"][1] = None
            with self.assertRaises(ValueError, msg=key):
                profile.audit(bad)

    def test_invalid(self):
        for d in (
            {"data": []},
            {"extra": "-1"},
            {"shapes": [True]},
            {"shapes": [0]},
            {"shapes": [1, 1]},
            {"bounds": {"a": ["1", "0"]}},
            {"data": [["e", "0", "1", "0"]]},
            {"data": [["e", "1", "?", "0"]]},
            {"tests": [["a", "1", "?", "0"]]},
            {"tests": [["e", "1", "2", "-1"]]},
            {"tests": [["e", "1", "2", "1", {"bad": "3"}]]},
        ):
            with self.assertRaises(ValueError, msg=d):
                profile.study(basic() | d)

    def test_resume_cli(self):
        models = examples()
        r = profile.study(models["blind"][0])
        self.assertEqual(profile.observe(r, OPEN), profile.study(models["eso"][0]))
        with self.assertRaises(ValueError):
            profile.observe(r, OPEN * 2)
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            p = Path(tmp) / "report.json"
            self.assertEqual(profile.main([str(EXAMPLES / "blind.toml"), "--json", str(p)]), 0)
            self.assertEqual(profile.main(["--audit", str(p)]), 0)
            self.assertEqual(profile.main(["--replay", str(p)]), 0)
            self.assertEqual(profile.main(["--resume", str(p), "--read", *OPEN]), 0)
            with self.assertRaises(SystemExit):
                profile.main(["--resume", str(p), "--read", *OPEN, "--json", str(p)])
            self.assertEqual(json.loads(p.read_text()), r)

    def test_isolate(self):
        s = basic() | {
            "tests": [["c", "2", "3/2", "0"], ["d", "2", "2", "0"], ["e", "1", "?", "0"]]
        }
        r = profile.study(s)
        with self.assertRaises(ValueError):
            profile.isolate(r, 1)
        small = profile.audit(profile.isolate(r, 1, joint=True))
        self.assertEqual([row[0] for row in small["input"]["data"]], ["c", "d"])
        self.assertIsNone(small["models"]["1"]["train"]["value"])
        path = ROOT / "reports/profile/ngc.json"
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            target = Path(tmp) / "reduced.json"
            self.assertEqual(
                profile.main(["--isolate", str(path), "--shape", "2", "--json", str(target)]), 0
            )
            small = profile.replay(target)
            rows = small["input"]["data"]
            self.assertEqual(len(rows), 2)
            for row in rows:
                m = profile.study(small["input"] | {"data": [row]})["models"]["2"]
                self.assertTrue(m["active"])
            self.assertEqual(len(profile.replay(path)["input"]["data"]), 21)

    def test_published_survey(self):
        summary = json.loads((ROOT / "reports/profile/summary.json").read_text())
        self.assertEqual(summary["rows"], 2650)
        self.assertEqual(
            summary["counts"]["free"], {"zero": 1, "1": 9, "2": 66, "3": 105, "rising": 127}
        )
        self.assertEqual(len(summary["pass3_fail2"]), 39)
        self.assertEqual(len(summary["also_fail2_radial5"]), 12)
        self.assertEqual(summary["held_out"]["3"]["matched"]["overlap"], 70)
