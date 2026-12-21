"""Exact changes of frame, singular scalar maps and differential obstructions."""

import io
import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import sympy as sp

from physics_cas import compare, frame_lean, frames
from physics_cas.curvature import phi
from physics_cas.frame_distance import primitive
from physics_cas.frame_maps import Theory, match, t, x
from physics_cas.frame_ode import identify
from physics_cas.lab import encode
from research import frame_checks

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/frames"
REPORTS = ROOT / "reports/frames"


def study(left, right, dimension=4, order=6):
    return frames.experiment({"dimension": dimension, "order": order, "left": left, "right": right})


def branches(*args, **kwargs):
    return study(*args, **kwargs).report["cases"][0]["branches"]


class FrameMaps(unittest.TestCase):
    def test_both_orientations(self):
        result = branches({"gauge": "1+phi"}, {"gauge": "1-phi"})
        self.assertEqual([b["status"] for b in result], ["DISTINCT", "EQUIVALENT"])
        self.assertEqual(result[1]["evidence"]["right_field"], "-x")

    def test_distinct_anchors(self):
        result = branches({"anchor": "2", "gauge": "phi-1"}, {"anchor": "-3", "gauge": "phi+4"})
        self.assertEqual(result[0]["evidence"]["right_field"], "x - 3")
        self.assertEqual(result[1]["test"], "slope")

    def test_two_channels_must_choose_same_orientation(self):
        run = study({"gauge": "1+phi", "energy": "phi"}, {"gauge": "1+phi", "energy": "-phi"})
        self.assertEqual(run.report["status"], "DISTINCT")
        self.assertEqual(
            [b["channel"] for b in run.report["cases"][0]["branches"]], ["energy", "gauge"]
        )

    def test_sign_lost_in_even_power(self):
        for term in ("1", "phi^2"):
            a, b = branches({"gauge": term}, {"gauge": "-(" + term + ")"}, 6)
            self.assertEqual(a["test"], "sign")
            self.assertEqual(b["test"], "sign")
        a, b = branches({"energy": "phi"}, {"energy": "-phi"}, 6)
        self.assertEqual((a["test"], b["status"]), ("sign", "EQUIVALENT"))

    def test_irrational_slope_and_stationary_profile(self):
        result = branches({"kinetic": "2", "gauge": "1+2*phi^2"}, {"gauge": "1+phi^2"})
        for branch in result:
            self.assertEqual(branch["status"], "EQUIVALENT")
            self.assertEqual(branch["evidence"]["branch"], "t**2 - 2")
        self.assertEqual(result[0]["slope"], "sqrt(2)")

    def test_rational_map_nonzero_offset(self):
        a = {"gauge": "1+phi/(1+phi)", "kinetic": "1/(1+phi)^4"}
        b = {"gauge": "1+phi"}
        result = branches(a, b)
        self.assertEqual(result[0]["evidence"]["right_field"], "x/(x + 1)")
        self.assertEqual(result[1]["test"], "slope")

    def test_arbitrarily_high_contact(self):
        run = study({"gauge": "1+phi^2"}, {"gauge": "1+phi^2+(phi^10)^2"}, order=2)
        for branch in run.report["cases"][0]["branches"]:
            self.assertEqual(branch["test"], "incompatible")
            self.assertIsNone(branch["first_difference"])
        self.assertEqual(run.report["status"], "DISTINCT")

    def test_no_false_match_when_only_other_channel_fails(self):
        a = {"gauge": "1+phi", "energy": "1+phi^2"}
        b = {"gauge": "1+phi", "energy": "1+phi^2+phi^5"}
        case = branches(a, b, order=2)[0]
        self.assertEqual((case["test"], case["channel"]), ("incompatible", "energy"))
        self.assertIsNone(case["first_difference"])

    def test_scalar_map_must_be_invertible(self):
        run = study({"gauge": "1+phi^4"}, {"gauge": "1+phi^2"})
        self.assertEqual(run.report["status"], "DISTINCT")
        self.assertTrue(all(b["test"] == "order" for b in run.report["cases"][0]["branches"]))

    def test_generated_pullbacks(self):
        # Synthesize the right action using the direct Weyl law. The solver is
        # given only the coefficients, not the scalar map or the metric factor.
        for d in (3, 4, 5, 6, 7):
            with self.subTest(d=d):
                a = Theory.create(d, 0, (1, 1, 1 + phi, 0))
                omega = 1 + phi
                B = omega ** (d - 2)
                y = 2 * phi - phi**2
                K = B * y.diff(phi) ** 2 - (d - 1) * (d - 2) * omega ** (d - 4)
                Z = omega ** (d - 4) * (1 + y)
                b = Theory.create(d, 0, (B, K, Z, 0))
                for left, right in ((a, b), (b, a)):
                    run = match(left, right)
                    self.assertEqual(run.report["status"], "EQUIVALENT")
                    self.assertEqual(run.branches[0].status, "EQUIVALENT")
                    self.assertEqual(run.branches[1].status, "DISTINCT")

    def test_kinetic_metric_may_include_curvature(self):
        case = branches({"curvature": "1+phi", "kinetic": "0"}, {})[0]
        self.assertEqual(case["status"], "EQUIVALENT")
        self.assertEqual(case["test"], "quadrature")

    def test_reject_singularities_and_cancelled_denominators(self):
        for model in (
            {"curvature": "-1"},
            {"curvature": "phi^2"},
            {"kinetic": "0"},
            {"gauge": "phi^3/phi"},
            {"kinetic": "-2"},
            {"anchor": "1", "energy": "1/(1-phi)"},
            {"kinetic": "(1/phi)^0"},
            {"curvature": "1+X"},
            {"gauge": "__import__('sys')"},
            {"anchor": "0.5"},
            {"unknown": "0"},
        ):
            with self.subTest(model=model), self.assertRaises(ValueError):
                study(model, {})
        for options in ({"order": 0}, {"order": 17}, {"order": True}, {"dimension": 2}):
            with self.subTest(options=options), self.assertRaises(ValueError):
                study({}, {}, **options)


class DistanceTests(unittest.TestCase):
    def test_even_zeros_and_growth_at_infinity(self):
        for j in (1, (x + 1) ** 2, 1 / (1 + x) ** 4, (1 + x) ** 2 / (1 - x) ** 6, 1 / (1 + x)):
            result = primitive(j, x)
            self.assertTrue(result.algebraic)
            R = result.solution
            self.assertEqual(sp.cancel(2 * j * R.diff(x) + sp.diff(j, x) * R - 2 * j), 0)
        self.assertEqual(primitive(1 / (1 + x) ** 4, x).solution, -x - 1)

    def test_double_pole_and_no_double_pole(self):
        for j in (
            1 / (1 + x) ** 2,
            1 / (1 + x * x),
            1 + x * x,
            (1 + 45 * x**2) / (1 - 3 * x**2) ** 2,
        ):
            result = primitive(j, x)
            self.assertFalse(result.algebraic)
            v = sp.Matrix(result.witness)
            self.assertFalse(any(result.matrix.T * v))
            self.assertEqual(v.dot(result.target), 1)

    def test_transcendental_distance_does_not_change_constant_channel(self):
        case = study({"curvature": "1-phi^2/6"}, {}).report["cases"][0]
        self.assertFalse(case["left"]["primitive"]["algebraic"])
        self.assertTrue(case["right"]["primitive"]["algebraic"])
        self.assertEqual(case["left"]["canonical_class"]["gauge"], "constant")
        self.assertEqual(case["status"], "EQUIVALENT")

    def test_algebraic_is_not_necessarily_rational(self):
        case = study({"kinetic": "1/(1+phi)", "gauge": "1+phi"}, {})
        self.assertEqual(case.report["cases"][0]["left"]["canonical_class"]["gauge"], "algebraic")
        case = study({"kinetic": "(1+phi)^2", "gauge": "1+phi"}, {})
        # H(s) = sqrt(1+2s) near zero.
        self.assertEqual(case.report["cases"][0]["left"]["canonical_class"]["gauge"], "algebraic")


class DifferentialTests(unittest.TestCase):
    def test_constant_logarithmic_rate(self):
        result = identify((x + 1) ** 2, 1 / (1 + x) ** 2, 2, x)
        self.assertEqual(result.rate, 1)
        self.assertEqual(result.obstruction, "constant_rate")

    def test_rational_power_is_not_rejected(self):
        relation = identify(x**2, sp.S.One, 1, x)
        self.assertEqual(relation.numerator, (4, 0))
        self.assertEqual(relation.denominator, (0, 1))
        self.assertIsNone(relation.obstruction)
        self.assertFalse(relation.coprime_test)
        for f in (x, 1 + x**2, (x + 1) / (x + 2), x**3 + 2 * x + 1):
            result = identify(sp.cancel(f), sp.S.One, 1, x)
            if result:
                self.assertFalse(result.obstruction or result.coprime_test)

    def test_exceptional_dimension(self):
        for d in (3, 4, 5, 6, 7, 9):
            model = Theory.create(d, 0, (1 - 3 * phi**2, 1, 1, 0))
            if d == 4:
                self.assertNotIn("gauge", model.differential)
            else:
                self.assertEqual(model.differential["gauge"].obstruction, "finite_limit")

    def test_mobius_obstruction(self):
        law = Theory.create(5, 0, (1 - 3 * phi**2, 1, 1, 0)).differential["gauge"]
        self.assertEqual(law.numerator, (4, -45))
        self.assertEqual(law.denominator, (4, -48))
        self.assertTrue(law.coprime_test)

    def test_bezout_on_implicit_constraint(self):
        r = x * t**2 + t - 1
        d = r + x**3 * t
        a, b, k, p = frame_lean.bezout(r, d)
        self.assertEqual(sp.expand(a * r + b * d - x**k * p), 0)
        self.assertNotEqual(p.subs(x, 0), 0)


class Integration(unittest.TestCase):
    def test_regenerate_all(self):
        for name in ("conformal", "implicit", "tuned", "dimension", "response"):
            with self.subTest(name=name):
                run = frames.replay(REPORTS / f"{name}.json")
                if name in ("dimension", "response"):
                    expected = {"comparison": compare.load(ROOT / f"examples/compare/{name}.toml")}
                else:
                    expected = tomllib.loads((EXAMPLES / f"{name}.toml").read_text())
                self.assertEqual(run.report["input"], expected)
                self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())

    def test_replay_detects_modified_evidence(self):
        with tempfile.TemporaryDirectory() as d:
            dest = Path(d) / "case.json"
            data = json.loads((REPORTS / "implicit.json").read_text())
            data["cases"][0]["branches"][0]["evidence"]["branch"] = "t-1"
            dest.write_text(encode(data))
            with self.assertRaises(ValueError):
                frames.replay(dest)

    def test_launch_from_report(self):
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as sink:
            dest = Path(d) / "run.json"
            src = ROOT / "reports/compare/dimension.json"
            self.assertEqual(
                frames.main(["--compare", str(src), "--series", "--json", str(dest)]), 0
            )
            self.assertIn("- 15*s**4", sink.getvalue())
            self.assertEqual(dest.read_bytes(), (REPORTS / "dimension.json").read_bytes())

    def test_order_never_decides_equivalence(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            dest = Path(d) / "run.json"
            self.assertEqual(
                frames.main([str(EXAMPLES / "tuned.toml"), "--order", "4", "--json", str(dest)]), 0
            )
            r = frames.replay(dest).report
            self.assertEqual(r["status"], "DISTINCT")
            self.assertIsNone(r["cases"][0]["branches"][0]["first_difference"])
            self.assertEqual(frames.main([str(EXAMPLES / "tuned.toml"), "--order", "0"]), 1)

    def test_no_pairs_or_unsupported_anchor(self):
        data = compare.load(ROOT / "examples/compare/dimension.toml")
        data["candidate"] = data["candidate"][:2]
        run = frames.experiment({"comparison": data})
        self.assertEqual(run.report["status"], "NO_PAIRS")
        with self.assertRaises(ValueError):
            run.certificate()
        data = compare.load(ROOT / "examples/compare/hair.toml")
        data["probes"] = {"ricci": "0"}
        run = frames.experiment({"comparison": data})
        self.assertEqual(run.report["status"], "INCOMPLETE")
        self.assertEqual(len(run.report["skipped"]), 3)

    def test_direct_field_substitution(self):
        controls = frame_checks.calculate()
        self.assertEqual(encode(controls), (REPORTS / "controls.json").read_text())
        self.assertEqual(sum(controls["checks"].values()), 167)
