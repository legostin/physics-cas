"""EIV bounds, action coverage and prediction tests on synthetic and published data."""

import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
from unittest.mock import patch

import sympy as sp

from physics_cas import enclose
from physics_cas.drive_models import Action
from physics_cas.enclose_distance import evaluate, integral, inverse_root
from physics_cas.enclose_drive import Campaign, sqrt_bounds
from physics_cas.enclose_family import Band, partition
from physics_cas.enclose_lean import certificate
from physics_cas.enclose_linear import System, compile_law
from physics_cas.enclose_plan import acceptable
from research.drive_inputs import excite
from research.enclose_inputs import EXAMPLES, cosmology, distances, fields


def example(name):
    return tomllib.loads((EXAMPLES / (name + ".toml")).read_text())


def simple():
    return {
        "unknowns": ["a", "b"],
        "readings": {"x": ["1", "2"], "y": ["4", "5"]},
        "equations": ["a*x+b-y", "2*a-b-3"],
    }


class ErrorBounds(unittest.TestCase):
    def test_real_interval_coverage(self):
        report = enclose.audit(enclose.study(simple()))
        row = report["linear"]
        self.assertEqual(row["status"], "outer")
        for x, y in product([Q(1), Q(7, 4), Q(2)], [Q(4), Q(9, 2), Q(5)]):
            a = (3 + y) / (x + 2)
            for name, value in [("a", a), ("b", 2 * a - 3)]:
                self.assertTrue(Band.parse(row["ranges"][name]).contains(value))
        self.assertIn("Generated.constraints", certificate(report))

    def test_correlated_vs_independent(self):
        spec = {"unknowns": ["a"], "readings": {"x": ["1", "2"]}, "equations": ["a-x", "a-x+1/4"]}
        self.assertEqual(enclose.study(spec)["linear"]["status"], "excluded")
        spec.update(readings={"x": ["1", "2"], "y": ["1", "2"]}, equations=["a-x", "a-y+1/4"])
        row = enclose.study(spec)["linear"]
        self.assertEqual(row["minimax"]["distance"], "1/4")
        self.assertEqual(row["status"], "outer")

    def test_rank_and_weak_bounds(self):
        self.assertEqual(
            enclose.study(simple() | {"equations": ["a+b"]})["linear"]["status"], "rank_deficient"
        )
        s = {"unknowns": ["a"], "readings": {"x": ["-1", "3"]}, "equations": ["a*x-1"]}
        self.assertEqual(enclose.study(s)["linear"]["status"], "unresolved")
        self.assertEqual(System.compile([sp.Symbol("x")], [], []).solve()["rank"], 0)

    def test_guards(self):
        for eq in ("a*b-1", "x*y+a", "a/x", "a^2-2", "f(2)"):
            with self.subTest(eq=eq), self.assertRaises(ValueError):
                compile_law(simple() | {"equations": [eq]})
        for key, value in [
            ("terms", True),
            ("terms", 3),
            ("unknowns", ["x"]),
            ("readings", {"x": ["2", "1"]}),
        ]:
            with self.assertRaises(ValueError):
                enclose.study(simple() | {key: value})

    def test_radial_sieve_and_audit(self):
        r = enclose.study(cosmology())
        self.assertEqual(len(r["trials"]), 15)
        self.assertEqual([r["trials"][i]["names"] for i in r["feasible"]], [["p1", "p4"]])
        self.assertEqual(r["unresolved"], [])
        with patch("physics_cas.drive_fit.maximize", side_effect=AssertionError):
            self.assertEqual(enclose.audit(r), r)
        r["trials"][0]["minimax"]["dual"] = {}
        with self.assertRaises(ValueError):
            enclose.audit(r)

    def test_sparse_boundary_and_no_outer_as_witness(self):
        raw = {
            "unknowns": ["a"],
            "readings": {"x": ["1", "2"], "y": ["2", "3"]},
            "equations": ["a-x", "a-y"],
            "terms": 1,
        }
        row = enclose.study(raw)
        self.assertEqual(row["trials"][0]["minimax"]["distance"], "1")
        self.assertEqual(row["feasible"], [0])
        other = enclose.study(simple() | {"terms": 2})
        self.assertIn(2, other["unresolved"])


class ActionSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = enclose.study(fields())

    def test_families_and_missing(self):
        gaps = enclose.study(example("gaps"))
        for report in (self.raw, gaps):
            self.assertEqual(report["classes"]["visible"]["status"], "excluded")
            boxes = report["classes"]["families"]
            self.assertEqual(len(boxes), 2)
            for f, k in zip(boxes, [Q(-3, 4), Q(3, 8)], strict=True):
                self.assertTrue(Band.parse(f["ranges"]["k"]).contains(k))
                self.assertTrue(Band.parse(f["ranges"]["lag"]).contains(Q(9, 16)))
                self.assertTrue(Band.parse(f["ranges"]["G12"]).contains(Q(3, 64)))
                self.assertEqual(Q(f["witness"]["model"]["stiffness"][-1][-1]), k)
        self.assertLess(Q(gaps["plan"]["threshold"]), Q(self.raw["plan"]["threshold"]))

    def test_nonscalar_hidden_block(self):
        s = fields()
        del s["probes"]
        s["error"] = "0"
        m = Action(
            "anisotropic",
            sp.eye(3),
            sp.Matrix([[3, 2, -1], [2, -4, 3], [-1, 3, 6]]) / 8,
            sp.eye(3)[:2, :],
            Q(1, 2),
        )
        s["data"] = excite(m, s, [Q(1)] + [Q(-1, 5), Q(3, 8), Q(0)] * 3)
        r = enclose.study(s)
        a = next(
            b for b in r["classes"]["families"] if Band.parse(b["ranges"]["k"]).contains(Q(3, 4))
        )
        self.assertTrue(Band.parse(a["ranges"]["G12"]).contains(Q(-3, 64)))
        self.assertTrue(a["witness"])
        self.assertEqual(r["classes"]["visible"]["status"], "excluded")

    def test_generated_mixed_directions_and_independent_groups(self):
        # Check elimination for general directions, including two independent sources.
        s = fields()
        s.pop("probes")
        s["error"] = "0"
        s["runs"] = [
            ["a", "g", ["2", "3"], 1],
            ["b", "g", ["1", "-1"], 1],
            ["c", "q", ["1", "2"], 1],
        ]
        m = Action("a", sp.eye(2), sp.Matrix([[1, 3], [3, -2]]) / 4, sp.eye(2), Q(1, 2))
        s["data"] = excite(m, s, [Q(1)] + [Q(-1, 2)] * 9)
        s["data"]["c"] = excite(m, s, [Q(2)] + [Q(0)] * 9)["c"]
        r = enclose.study(s)
        self.assertEqual(r["classes"]["visible"]["status"], "outer")
        self.assertEqual(
            r["classes"]["visible"]["witness"]["model"]["stiffness"], m.input()["stiffness"]
        )

    def test_gaps_empty_and_prehistory(self):
        raw = fields()
        raw["data"]["pushG"][0][1] = "1"
        with self.assertRaises(ValueError):
            Campaign.read(raw)
        for k in raw["data"]:
            raw["data"][k] = [["?", "?"]] * 10
        r = enclose.study(raw)
        self.assertEqual(r["classes"]["hidden"], "rank_deficient")
        self.assertEqual(r["plan"]["status"], "need_two_families")

    def test_witness_distinct_from_cover(self):
        r = enclose.study(fields() | {"denominator": 0})
        self.assertEqual(r["plan"], self.raw["plan"])
        self.assertTrue(all(not f["witness"] for f in r["classes"]["families"]))
        self.assertEqual(
            enclose.observe(r, example("readings"))["test"]["results"]["family2"]["status"],
            "unresolved",
        )

    def test_probe_gain_and_strength(self):
        self.assertEqual(self.raw["plan"]["selected"], "pushG")
        for edit in (
            {"strength": "0"},
            {"gain": ["1/2", "3/2"]},
            {"error": self.raw["plan"]["threshold"]},
        ):
            raw = fields()
            raw["probes"].update(edit)
            self.assertEqual(enclose.study(raw)["plan"]["status"], "unresolved")
        for edit in ({"gain": ["0", "1"]}, {"directions": [["a", ["1", "1"]]]}):
            raw = fields()
            raw["probes"].update(edit)
            with self.assertRaises(ValueError):
                enclose.study(raw)

    def test_monitor_with_negative_value(self):
        # y0=(1,0), y1=(-1/2,0), gain in [1,2].
        vals = {"first": ["1", "0"], "second": ["-1/2", "0"], "monitor": "-1"}

        def solve():
            return acceptable(
                (Q(1), Q(0)), Band(Q(1), Q(2)), Q(1), Q(1), Q(0), vals, [Band(Q(0), Q(0))] * 2
            )

        self.assertEqual(solve(), ["1", "-1/2"])
        vals["monitor"] = "-2"
        self.assertIsNone(solve())

    def test_reopen_and_export(self):
        obs = example("readings")
        t = enclose.observe(self.raw, obs)
        self.assertEqual(t["plan"], self.raw["plan"])
        self.assertEqual(t["test"]["results"]["family1"]["status"], "excluded")
        self.assertEqual(t["test"]["results"]["family2"]["status"], "witness")
        with self.assertRaises(ValueError):
            enclose.observe(t, obs)
        with self.assertRaises(ValueError):
            enclose.observe(self.raw, obs | {"device": "pushE"})
        opts = tomllib.loads((EXAMPLES.parent / "drive/options.toml").read_text())
        self.assertEqual(len(enclose.export(self.raw, opts)["models"]), 4)

    def test_audit_without_optimizer(self):
        with patch("physics_cas.drive_fit.maximize", side_effect=AssertionError):
            self.assertEqual(enclose.audit(self.raw), self.raw)
        r = deepcopy(self.raw)
        r["classes"]["families"][0]["ranges"]["G12"][0] = "3"
        with self.assertRaises(ValueError):
            enclose.audit(r)

    def test_interval_arithmetic(self):
        for x in (sp.Rational(0), sp.Rational(1, 4), sp.Rational(7, 3)):
            l, h = sqrt_bounds(x)
            self.assertTrue(l * l <= x <= h * h)
        z = Band(Q(-1), Q(2))
        self.assertEqual(z.square(), Band(Q(0), Q(4)))
        q = {key: Band(Q(0), Q(0)) for key in ("U", "V", "W", "B", "D", "J", "lag")}
        q["B"] = Band(Q(1), Q(2))
        self.assertFalse(partition(q)[1])


class TestDistance(unittest.TestCase):
    def test_quadrature(self):
        # Constant rate and an exact antiderivative for P=x^4.
        for a, b, t in [(1, 0, Q(100)), (0, 1, Q(50))]:
            l, h = integral((Q(a), Q(b)), (0, 4), Q(1), 128)
            self.assertTrue(l <= t <= h)
        self.assertTrue(inverse_root(Q(2))[0] ** 2 <= 5000 * 10**28 < inverse_root(Q(2))[1] ** 2)

    def test_all_power_pairs_and_nonconclusion(self):
        r = enclose.study(distances())["bracket"]
        self.assertEqual(r["lower"]["factor"], "144801/100000")
        self.assertEqual(r["upper"]["factor"], "72401/50000")
        self.assertEqual(len(r["lower"]["trials"]), 10)
        self.assertEqual(
            [x["powers"] for x in r["upper"]["trials"] if x["status"] == "witness"], [[0, 3]]
        )
        self.assertEqual(
            enclose.study(distances() | {"top": 10000})["bracket"]["status"], "unresolved"
        )

    def test_strict_input(self):
        for powers in ([1, 1], [3, 0], ["1", 2]):
            with self.assertRaises(ValueError):
                enclose.study(distances() | {"powers": powers})
        with self.assertRaises(ValueError):
            evaluate([(Q(1),) * 5] * 2, [0, 1], Q(0), 8)

    def test_cli(self):
        with (
            tempfile.TemporaryDirectory() as root,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            dest = Path(root) / "results.json"
            self.assertEqual(enclose.main([str(EXAMPLES / "desi.toml"), "--json", str(dest)]), 0)
            for flag in ["--audit", "--replay"]:
                self.assertEqual(enclose.main([flag, str(dest)]), 0)
            r = json.loads(dest.read_text())
            r["feasible"] = []
            dest.write_text(json.dumps(r))
            for flag in ["--audit", "--replay"]:
                self.assertEqual(enclose.main([flag, str(dest)]), 1)
            with self.assertRaises(SystemExit):
                enclose.main(["--resume", str(dest)])
