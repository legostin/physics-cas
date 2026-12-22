"""Exact support inference, intervention planning and the scalar return test."""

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

import mpmath as mp

from physics_cas import feedback as api
from physics_cas.feedback_echo import quadratic
from physics_cas.feedback_models import read
from physics_cas.feedback_plan import paired, span
from research.feedback_inputs import EXAMPLES, axial, echo, mediated, revealed

E, G, ZERO = ["1", "0"], ["0", "1"], ["0", "0"]


def system(a=1, b=2, c=0, d=3):
    return {
        "fields": ["E", "G"],
        "limit": "8",
        "data": [
            ["a", E, [], E, str(a), "0"],
            ["b", G, [], E, str(b), "0"],
            ["c", E, [], G, str(c), "0"],
            ["d", G, [], G, str(d), "0"],
        ],
    }


def direct(y, k="0"):
    return {"kind": "echo", "diagonal": ["2", "0"], "fourth": [str(y), "0"], "curvature": [k, "0"]}


class FeedbackTests(unittest.TestCase):
    def test_strict_support(self):
        r = api.audit(api.study(system()))
        self.assertEqual(r["necessary"], ["A[E,G]"])
        self.assertEqual(r["allowed"], r["necessary"])
        self.assertIn("conflict", r["symmetric"]["fit"])
        self.assertEqual(r["graphs"][-1]["forced_zero"], "A[G,E]")
        self.assertEqual([g["possible"] for g in r["graphs"]], [False, True, False, False])

    def test_joint_nonzero(self):
        s = system()
        s["data"] = s["data"][:1]
        r = api.study(s)
        for g in r["graphs"]:
            self.assertTrue(g["possible"])
            self.assertEqual(
                [
                    k
                    for k, x in zip(r["names"], g["point"], strict=True)
                    if k in r["allowed"] and Q(x)
                ],
                g["edges"],
            )
        self.assertEqual(r["necessary"], [])

    def test_disjoint_compatible_edges(self):
        # b+c=1 via a mixed channel and two fixed zeros.
        s = system(0, 1, 0, 0)
        s["data"] = [s["data"][0], s["data"][-1], ["mixed", ["1", "1"], [], ["1", "1"], "1", "0"]]
        r = api.study(s)
        self.assertEqual([g["possible"] for g in r["graphs"]], [False, True, True, True])
        self.assertEqual(r["necessary"], [])
        self.assertNotIn("conflict", r["symmetric"]["fit"])

    def test_contradiction(self):
        s = system()
        s["data"].append(["bad", G, [], E, "5", "0.1"])
        r = api.audit(api.study(s))
        self.assertIn("conflict", r["fit"])
        self.assertNotIn("graphs", r)
        self.assertIn("import PhysicsCAS.Feedback", api.certificate(r))
        with self.assertRaises(ValueError):
            api.export(r)

    def test_indirect_path(self):
        r = api.study(mediated())
        self.assertEqual(len(r["graphs"]), 64)
        self.assertNotIn("A[G,E]", r["allowed"])
        self.assertGreater(Q(r["forecasts"][0]["range"][0]), 0)
        self.assertEqual(
            r["forecasts"][0]["onset"], {"status": "forced", "order": 4, "derivative": ["1", "1"]}
        )

    def test_onset_after_free_flight(self):
        rows = [["viaV", "-1/4", ZERO, E, [], G], ["viaX", "1/4", E, ZERO, [], G]]
        s = system(c=-4) | {"forecasts": rows, "order": 1}
        a, b = api.study(s)["forecasts"]
        self.assertEqual(a["onset"], {"status": "forced", "order": 3, "derivative": ["4", "4"]})
        self.assertEqual(b["onset"]["order"], 2)
        del s["data"][2]
        self.assertEqual(api.study(s)["forecasts"][1]["onset"]["status"], "unresolved")

    def test_no_observable_motion(self):
        s = system(2, 1, 1, 2) | {
            "forecasts": [["cancel", "200", ["1", "1"], ZERO, [], ["1", "-1"]]],
            "order": 1,
        }
        r = api.study(s)["forecasts"][0]
        self.assertEqual(r["onset"], {"status": "free"})
        self.assertEqual(r["range"], ["0", "0"])

    def test_all_bundles(self):
        s = axial()
        p = read(s)
        d = api.study(s)["plan"]
        self.assertEqual(len(p.options()), 37)
        self.assertLess(len(d["trials"]), d["options"])
        scores = []
        for cost, count, ids in p.options():
            rows = paired(p, ids)
            rank = sorted((Q(span(p, rows, j, None)["bound"]) for j in p.edges), reverse=True)
            scores.append((rank, cost, count, ids))
        rank, _, _, ids = min(scores)
        self.assertEqual([p.probes[i].name for i in ids], d["selected"])
        self.assertEqual(rank[0], Q(d["diameter"]))
        self.assertEqual(rank[0], Q(3, 500))

    def test_ties_and_budget(self):
        s = system()
        del s["data"][1]
        s["probes"] = [
            [name, G, [], E, "0.01", cost]
            for name, cost in [("expensive", 2), ("cheap", 1), ("same", 1)]
        ]
        d = api.study(s | {"budget": 2})["plan"]
        self.assertEqual(d["selected"], ["cheap"])
        self.assertEqual(d["diameter"], "1/50")
        self.assertEqual(api.study(s | {"budget": 0})["plan"]["selected"], [])

    def test_invalid_inputs(self):
        for data in ([], [["none", ZERO, [], E, "1", "0"]], [["v", E, [], E, "1", "-1"]]):
            with self.assertRaises(ValueError):
                read(system() | {"data": data})
        for bad in ({"order": 33}, {"fields": ["G", "G"]}, {"budget": True}, {"limit": 2}):
            with self.assertRaises(ValueError):
                read(system() | bad)

    def test_resume(self):
        r = api.study(axial())
        self.assertEqual(r["entries"]["B[E,drive]"]["range"], ["3", "3"])
        before = deepcopy(r)
        for readings in (
            ["crossE=4", "crossE=7"],
            ["crossG=0", "tiltE=1", "flipG=1"],
            ["missing=1"],
        ):
            with self.assertRaises(ValueError):
                api.observe(r, readings)
        self.assertEqual(before, r)
        a = api.observe(r, ["crossE=-117/16"])
        self.assertEqual(a["plan"]["selected"], ["crossG"])
        b = api.observe(a, ["crossG=351/16"])
        self.assertEqual(b["necessary"], ["A[E,G]", "A[G,E]"])
        self.assertEqual(b["input"]["budget"], 0)
        with self.assertRaises(ValueError):
            api.flow_source(b)

    def test_audit(self):
        r = api.study(axial())
        with patch("physics_cas.repair_fit.optimize", side_effect=AssertionError):
            self.assertEqual(r, api.audit(r))
            for path in (
                ["entries", "A[E,G]", "proof", 0, "bound"],
                ["plan", "trials", 0, "spans", "A[E,G]", "dual"],
                ["forecasts", 0, "tail"],
                ["graphs", 3, "point", 1],
                ["plan", "selected"],
            ):
                bad = deepcopy(r)
                item = bad
                for k in path[:-1]:
                    item = item[k]
                item[path[-1]] = {} if path[-1] == "dual" else "777"
                with self.assertRaises(ValueError):
                    api.audit(bad)

    def test_common_trajectory(self):
        r = api.study(axial())
        forced, mixed, _ = r["forecasts"]
        self.assertEqual(forced["invariant"]["space"][0]["coordinates"], ["-237/16"])
        self.assertIsNone(mixed["invariant"])
        self.assertEqual(sum(g["possible"] for g in r["graphs"]), 4)

    def test_two_dimensional_span(self):
        s = mediated()
        s["data"] = s["data"][:6]
        for row, y in zip(s["data"], [0, 1, 0, 1, 0, 0], strict=True):
            row[-2] = str(y)
        r = api.study(s)
        self.assertEqual(len(r["forecasts"][0]["invariant"]["space"]), 2)
        self.assertIsNone(r["modes"])

    def test_time_bounds(self):
        s = revealed(["crossE", "crossG"], width="0")
        s["forecasts"] = [
            ["probe" + str(i), t, E, E, ["0"], G] for i, t in enumerate(["1/4", "-1/4", "0"])
        ]
        r = api.study(s)
        with mp.workdps(80):
            for pred, row in zip(r["forecasts"], s["forecasts"], strict=True):
                t = mp.mpf(row[1])

                def solution(k, t=t):
                    w = mp.sqrt(k) / 4
                    return mp.cos(w * t) + mp.sin(w * t) / w

                value = 3 * (solution(237) - solution(117)) / 10
                lo, hi = map(mp.mpf, pred["range"])
                self.assertLessEqual(lo, value)
                self.assertLessEqual(value, hi)
                self.assertLess(hi - lo, mp.mpf("1e-19"))
        self.assertEqual(r["forecasts"][-1]["range"], ["0", "0"])

    def test_tail_guard(self):
        s = system(c=1) | {"order": 1, "forecasts": [["far", "100", E, ZERO, [], G]]}
        with self.assertRaisesRegex(ValueError, "order"):
            api.study(s)
        s["forecasts"][0][2] = ZERO
        self.assertEqual(api.study(s)["forecasts"][0]["range"], ["0", "0"])

    def test_modes(self):
        for params, count in [((0, 1, 2, 0), 0), ((2, 1, 0, 2), 1), ((2, 0, 0, 2), 2)]:
            r = api.audit(api.study(system(*params)))
            self.assertEqual(len(r["modes"]["rational"]), count)
            self.assertEqual(r["modes"]["complete"], count == 2)
            self.assertEqual(tomllib.loads(api.flow_source(r)), api.export(r))

    def test_echo_sign(self):
        for y, sign in [(3, "negative"), (4, "unresolved"), (5, "positive")]:
            self.assertEqual(api.study(direct(y))["echo"]["sign"], sign)
        self.assertEqual(api.study(direct(7, "-5"))["echo"]["range"], ["-2", "-2"])
        self.assertEqual(api.study(direct(9) | {"curvature": "?"})["echo"]["range"], None)
        self.assertEqual(
            api.study(direct(5) | {"fourth": ["5", "1"]})["echo"]["sign"], "unresolved"
        )

    def test_central_readout(self):
        self.assertEqual(quadratic((Q(-3), Q(2)), Q(-2))[0], (-8, 1))
        s = echo()
        s["diagonal"] = ["-1", "1"]
        s["fourth"] = ["0", "0"]
        s["spatial"] = {
            "operator": ["1", "-4"],
            "third": "0",
            "fourth": "0",
            "samples": [["1", "0", "0", "0"]],
        }
        self.assertEqual(api.study(s)["echo"]["range"], ["0", "1"])
        s["spatial"]["samples"].append(["2", "100", "0", "0"])
        r = api.study(s)
        self.assertEqual(r["echo"]["sign"], "inconsistent")
        with self.assertRaises(ValueError):
            api.certificate(r)

    def test_echo_step(self):
        r = api.study(echo())
        self.assertEqual(r["echo"]["best"], "1/16")
        s = echo(selected=[Q(1, 16)])
        row = s["spatial"]["samples"][3]
        values = [row[0] + "=" + ",".join(row[1:3])]
        opened = api.observe(r, values)
        self.assertEqual(opened, api.study(s))
        self.assertEqual(opened["echo"]["sign"], "positive")
        with self.assertRaises(ValueError):
            api.observe(opened, values)
        self.assertIsNone(r["echo"]["range"])
        with self.assertRaises(ValueError):
            api.study(echo() | {"curvature": "?"})

    def test_cli(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            path = Path(tmp) / "source.json"
            flow = Path(tmp) / "out.toml"
            self.assertEqual(api.main([str(EXAMPLES / "source.toml"), "--json", str(path)]), 0)
            self.assertEqual(api.main(["--audit", str(path)]), 0)
            self.assertEqual(api.main(["--replay", str(path), "--export", str(flow)]), 1)
            self.assertFalse(flow.exists())
            self.assertEqual(api.main([str(EXAMPLES / "exact.toml"), "--export", str(flow)]), 0)
            self.assertEqual(flow.read_text(), (EXAMPLES / "free.toml").read_text())
            d = json.loads(path.read_text())
            d["plan"]["diameter"] = "0"
            path.write_text(json.dumps(d))
            for mode in ("--audit", "--replay"):
                self.assertEqual(api.main([mode, str(path)]), 1)
            with self.assertRaises(SystemExit):
                api.main(["--resume", str(path), "--read", "crossG=1", "--json", str(path)])
