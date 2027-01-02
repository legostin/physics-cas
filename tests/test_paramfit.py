import contextlib
import io
import json
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

from physics_cas import commands, paramfit_lean
from physics_cas import paramfit as pf
from research.half_inputs import EX, OUT, load


def fit(a, b):
    return pf.audit(pf.study({"features": a, "rhs": b}))


class ParamFit(unittest.TestCase):
    def test_observe(self):
        initial = pf.study(load("branches"))
        self.assertEqual(initial["rational"], ["-2", "2"])
        self.assertEqual(initial["solution"], [["1"], ["3"]])
        selected = pf.observe(initial, load("choose"))
        self.assertEqual(selected["condition"], ["-2", "1"])
        self.assertEqual(selected["rational"], ["2"])
        self.assertEqual(pf.observe(selected, load("clash"))["condition"], ["1"])
        self.assertEqual(len(initial["input"]["features"]), 3)

    def test_real_roots_and_multiplicities(self):
        for coefficients, count, rationals in (
            ([0], None, []),
            ([1], 0, []),
            ([1, 0, 1], 0, []),
            ([-2, 0, 1], 2, []),
            ([4, -4, 1], 1, ["2"]),
            ([-2, -1, 1], 2, ["-1", "2"]),
            ([2, -2, -1, 1], 3, ["1"]),
        ):
            with self.subTest(poly=coefficients):
                r = fit([[0]], [coefficients])
                self.assertEqual(r["real_count"], count)
                self.assertEqual(r["rational"], rationals)
                self.assertEqual(r["rank"], 0)
                self.assertIsNone(r["sparse"])
                self.assertIn("theorem pivots", paramfit_lean.certificate(r))
        self.assertEqual(fit([[0]], [[4, -4, 1]])["condition"], ["4", "-4", "1"])

    def test_kernel_and_fraction(self):
        r = fit([[0, "1/3", 1], [0, 1, 3]], [[2], [1, "1/2"]])
        self.assertEqual(r["free_weights"], 2)
        self.assertEqual(r["columns"], [1])
        self.assertEqual(r["solution"], [["0"], ["6"], ["0"]])
        self.assertEqual(r["rational"], ["10"])
        self.assertIsNone(r["sparse"])

    def test_sparsity(self):
        A = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        s = fit(A, [[1, 0, 1], [1], [0]])["sparse"]
        self.assertEqual(s, {"minimum": 2, "generic": 2, "condition": ["0"], "drop": []})
        s = fit(A, [[-2, 0, 1], [0, 1], [-2, 0, 1]])["sparse"]
        self.assertEqual(s["condition"], ["-2", "0", "1"])
        self.assertEqual(s["drop"], [{"factor": ["-2", "0", "1"], "indices": [0, 2]}])
        r = fit(A, [[0, 0, 1], [-1, 1], [1]])
        self.assertEqual(r["sparse"]["condition"], ["0", "-1", "1"])
        self.assertEqual(r["sparse"]["minimum"], 2)
        self.assertNotIn("theorem sparsest", paramfit_lean.certificate(r))
        self.assertIn("theorem sparsest", paramfit_lean.certificate(fit([[1]], [[2, 3]])))

    def test_independent_obstruction_and_solution(self):
        r = fit([[1], [1], [1]], [[0], [-2, 1, 1], [3, -4, 1]])
        self.assertEqual(r["condition"], ["-1", "1"])
        with patch.object(pf, "solve", side_effect=AssertionError):
            self.assertIs(pf.audit(r), r)
        for key in ("dual", "multipliers", "solution"):
            bad = deepcopy(r)
            bad[key][0] = ["10"]
            with self.assertRaises(ValueError):
                pf.audit(bad)
        for key, value in {
            "format": "?",
            "condition": ["2", "-2"],
            "solution": [["00"]],
            "rows": [4],
            "rank": True,
            "xxx": True,
            "real_count": False,
            "status": "free",
            "sparse": {},
        }.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                paramfit_lean.certificate(r | {key: value})
        with self.assertRaises(ValueError):
            pf.audit({})

    def test_invalid(self):
        d = load("branches")
        for bad in (
            None,
            [],
            d | {"x": 1},
            d | {"rhs": []},
            d | {"features": [[1, 2]]},
            d | {"features": [[1, 2], [1], [1, 2]]},
            d | {"rhs": [[], [0], [0]]},
        ):
            with self.assertRaises(ValueError):
                pf.study(bad)
        for x in (True, 0.5, "k", "1/0", "NaN", 10**41, None):
            with self.assertRaises(ValueError):
                fit([[1]], [[x]])
        for a, b in (([[1] * 13], [[1]]), ([[1]], [[0] * 14]), ([[0]] * 65, [[1]] * 65)):
            with self.assertRaises(ValueError):
                fit(a, b)
        with self.assertRaises(ValueError):
            pf.observe(pf.study(d), {"features": [[1]], "rhs": [[1]]})

    def test_cli(self):
        self.assertIs(commands.engine("paramfit"), pf)
        with (
            tempfile.TemporaryDirectory() as d,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            r = Path(d) / "r.json"
            doc = Path(d) / "r.lean"

            def go(*args):
                return pf.main(list(map(str, args)))

            self.assertEqual(go(EX / "branches.toml", "--json", r, "--emit", doc), 0)
            self.assertEqual(go("--audit", r), 0)
            self.assertEqual(go("--replay", r), 0)
            self.assertEqual(go("--resume", r, "--read", EX / "choose.toml", "--emit", doc), 0)
            self.assertEqual(doc.read_bytes(), (EX / "choose.lean").read_bytes())
            self.assertEqual(r.read_bytes(), (OUT / "branches.json").read_bytes())
            self.assertTrue(commands.replay_one(r)["ok"])
            r.write_text(json.dumps(json.loads(r.read_text()) | {"condition": ["0"]}))
            self.assertEqual(go("--audit", r), 1)
            self.assertFalse(commands.replay_one(r)["ok"])
