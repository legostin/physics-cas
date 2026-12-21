"""Operator identification, exact observation cells and proof regeneration."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from itertools import combinations
from math import comb
from pathlib import Path

import sympy as sp

from physics_cas import compare, curved, observations, windows
from physics_cas.curvature import phi
from physics_cas.lab import encode

ROOT = Path(__file__).resolve().parents[1]
MODELS = ROOT / "examples/compare"
REPORTS = ROOT / "reports/compare"
x, t, a, b = sp.symbols("x t a b")


def flat(**spec):
    return {
        "coordinates": ["t", "x"],
        "parameters": ["a"],
        "metric": [["-1", "0"], ["0", "1"]],
        "theory": {"energy": "a*phi^2/2"},
    } | spec


def study(**options):
    return {
        "axis": "x",
        "observer": "t",
        "at": {"t": "0"},
        "interval": ["0", "1"],
        "models": {"flat": flat()},
        "infer": ["a"],
        "candidate": [
            {"name": "one", "model": "flat", "parameters": {"a": "1"}},
            {"name": "two", "model": "flat", "parameters": {"a": "2"}},
        ],
        "setting": [{"name": "first", "parameters": {}}],
        "probes": {"mass2": "0"},
    } | options


def profile(f, **kw):
    return observations.Profile(None, kw, {}, {"test": sp.sympify(f)})


class Windows(unittest.TestCase):
    def test_cover_beats_greedy(self):
        pairs = tuple(combinations("abcd", 2))
        options = [
            windows.Choice("s", str(k), 0, tuple(pairs[i] for i in subset))
            for k, subset in enumerate(((0, 1, 2, 3), (0, 1, 4), (2, 3, 5), (1,)))
        ]
        total, plan = windows.minimum_cover(options)
        self.assertEqual(total, set(pairs))
        self.assertEqual([c.probe for c in plan], ["1", "2"])

    def test_bernstein_reconstruction(self):
        p = 3 * x**4 - 7 * x**2 + 2 * x + 13
        lower, upper = sp.Rational(-4, 7), sp.Rational(5, 9)
        coefficients = windows.bernstein(p, x, lower, upper)
        expanded = sum(
            v * comb(4, i) * (x - lower) ** i * (upper - x) ** (4 - i)
            for i, v in enumerate(coefficients)
        )
        self.assertEqual(sp.expand(expanded / (upper - lower) ** 4 - p), 0)

    def test_common_domain_can_be_empty(self):
        profiles = {"a": profile(0, c=x), "b": profile(1, c=-x)}
        found, cells = windows.arrangement("s", profiles, x, (-1, 1), {"test": 0})
        self.assertFalse(found or cells["accessible_cells"])

    def test_thin_cell_and_pole(self):
        eps = sp.Rational(1, 10**10)
        profiles = {"a": profile(0, c=x - 1), "b": profile(1 / (x - 1), c=1 + eps - x)}
        found, _ = windows.arrangement("s", profiles, x, (0, 2), {"test": 0})
        self.assertEqual(len(found), 1)
        w = windows.window(found[0], profiles, x, (0, 2), sp.S.Zero)
        lo, hi = w.interval
        self.assertTrue(1 < lo < hi < 1 + eps)

    def test_moving_sign_different_positions(self):
        profiles = {"a": profile(0), "b": profile(x), "c": profile(1)}
        found, _ = windows.arrangement("s", profiles, x, (0, 1), {"test": sp.Rational(1, 4)})
        total, plan = windows.minimum_cover(found)
        self.assertEqual(len(total), 3)
        self.assertEqual(len(plan), 2)
        self.assertTrue(plan[0].point < sp.Rational(1, 2) < plan[1].point)

    def test_invisible_point_does_not_split_pair(self):
        # Separation would require x >= 1, where the observer becomes null.
        profiles = {"a": profile(0, c=1 - x), "b": profile(x)}
        options, _ = windows.arrangement("s", profiles, x, (0, 2), {"test": sp.Rational(1, 2)})
        self.assertFalse(options)

    def test_near_endpoint_irrational_root(self):
        profiles = {"a": profile(0, c=2 - x**2), "b": profile(1)}
        lo = sp.Rational(1414213562, 10**9)
        found, _ = windows.arrangement("s", profiles, x, (lo, 2), {"test": 0})
        self.assertEqual(len(found), 1)
        self.assertTrue(lo < found[0].point < sp.sqrt(2))


class Comparisons(unittest.TestCase):
    def test_closed_error_intervals_touch(self):
        run = compare.experiment(study(probes={"mass2": "1/2"}))
        self.assertEqual(run.report["status"], "INDISTINGUISHABLE")
        self.assertFalse(run.report["identical_profiles"])
        self.assertEqual(run.report["identification"]["rank"], 1)
        with self.assertRaises(ValueError):
            run.certificate()
        self.assertEqual(
            compare.experiment(study(probes={"mass2": "49/100"})).report["status"], "SEPARATED"
        )

    def test_observer_and_signature(self):
        for model in (
            flat(metric=[["-1", "0"], ["0", "-1"]]),
            flat(metric=[["0", "1"], ["1", "0"]]),
            flat(theory={"kinetic": "-1", "energy": "a*phi^2/2"}),
        ):
            run = compare.experiment(study(models={"flat": model}))
            self.assertEqual(run.report["status"], "NO_DOMAIN")
            self.assertEqual(run.report["identification"]["rank"], 0)
            self.assertFalse(run.report["identical_profiles"])

    def test_null_observer_cannot_measure_electric_field(self):
        model = flat(metric=[["0", "1"], ["1", "0"]])
        run = compare.experiment(study(models={"flat": model}, probes={"electric2": "0"}))
        self.assertEqual(run.report["status"], "NO_DOMAIN")
        self.assertFalse(run.plan)

    def test_matched_charts_only(self):
        with self.assertRaises(ValueError):
            compare.experiment(
                study(models={"flat": flat(), "other": flat(coordinates=["y", "x"])})
            )

    def test_linearization_requirements(self):
        sys = curved.model(flat()).system
        for obj in (
            replace(sys, scalar=x),
            replace(sys, kinetic=0),
            replace(sys, gauge=1 + phi),
            replace(sys, curvature=1 + phi),
            replace(sys, energy=phi),
        ):
            with self.assertRaises(ValueError):
                observations.linear_mass(obj)
        self.assertEqual(observations.linear_mass(replace(sys, kinetic=3)), a / 3)

    def test_scalar_first_difference(self):
        sys = curved.model(flat()).system
        other = replace(sys, kinetic=(1 + phi**5) / (1 - phi**7))
        self.assertEqual(
            observations.first_difference(sys, other, {}),
            {"metric": 7, "maxwell": None, "scalar": 6},
        )
        self.assertIsNone(observations.first_difference(sys, replace(sys, scalar=t), {}))
        self.assertIsNone(observations.first_difference(sys, replace(sys, gauge=2), {}))

    def test_common_locus(self):
        spec = study(models={"flat": flat(theory={"energy": "a^2-1"}, solve=["a"])}, infer=[])
        with self.assertRaises(ValueError):
            compare.experiment(spec)
        guard = study(models={"flat": flat(nonzero=["a-2"])})
        with self.assertRaises(ValueError):
            compare.experiment(guard)

    def test_affine_identification_rejects_nonlinearity_and_changing_domain(self):
        for model in (flat(theory={"energy": "a^2*phi^2"}), flat(nonzero=["a*x-2"])):
            with self.assertRaises(ValueError):
                compare.experiment(study(models={"flat": model}))
            self.assertEqual(
                compare.experiment(study(models={"flat": model}, infer=[])).report["status"],
                "SEPARATED",
            )

    def test_reject_bad_data(self):
        for change in (
            {"infer": ["b"]},
            {"at": {}},
            {"observer": "z"},
            {"interval": ["0", "0"]},
            {"probes": {"R": "0"}},
            {"probes": {"scalar": "-1"}},
            {"setting": [{"name": "s", "parameters": {"a": "1"}}]},
            {"candidate": study()["candidate"] * 2},
            {"positive": ["area"]},
            {"models": {"flat": flat(theory={"energy": "phi"})}},
            {"extra": True},
        ):
            with self.subTest(change=change), self.assertRaises((TypeError, ValueError)):
                compare.experiment(study(**change))

    def test_no_assumption_of_independent_direction_at_one_point(self):
        profiles = {"one": profile(a * x + b / (1 + x))}
        identity = observations.directions(profiles, (a, b), x)
        self.assertEqual(identity["rank"], 2)
        self.assertEqual(identity["nullspace"], [])

    def test_gauge_potential_is_not_a_readout(self):
        data = study(infer=[], models={"flat": flat(), "gauge": flat(vector=["2*x*t", "t^2"])})
        data["candidate"][1]["model"] = "gauge"
        data["probes"] = {"field2": "0", "electric2": "0"}
        run = compare.experiment(data)
        self.assertEqual(run.report["status"], "INDISTINGUISHABLE")
        self.assertEqual(
            run.report["settings"]["first"]["common_chart_groups"]["strength"], [["one", "two"]]
        )

    def test_replay_rejects_tampering(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "copy.json"
            saved = compare.experiment(study()).report
            path.write_text(encode(saved))
            self.assertTrue(compare.replay(path).plan)
            saved["plan"][0]["closed_interval"][0] = "-3"
            path.write_text(encode(saved))
            with self.assertRaises(ValueError):
                compare.replay(path)

    def test_cli_override_and_replay(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            src = str(MODELS / "dimension.toml")
            path = Path(d) / "data.json"
            self.assertEqual(compare.main([src, "--error", "mass2=1", "--json", str(path)]), 2)
            self.assertEqual(json.loads(path.read_text())["status"], "INDISTINGUISHABLE")
            self.assertEqual(compare.main(["--replay", str(path)]), 0)
            self.assertEqual(compare.main([src, "--error", "unknown=1"]), 1)


class PublishedCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runs = {
            name: compare.replay(REPORTS / f"{name}.json")
            for name in ("response", "hair", "dimension")
        }

    def test_sources(self):
        for name, run in self.runs.items():
            self.assertEqual(run.report["input"], compare.load(MODELS / f"{name}.toml"))
            self.assertEqual(run.certificate(), (MODELS / f"{name}.lean").read_text())
            for w in run.plan:
                self.assertTrue(all(min(values) > 0 for values in w.polynomials.values()))

    def test_three_theories_same_metric(self):
        run = self.runs["hair"]
        self.assertEqual(run.report["status"], "SEPARATED")
        self.assertEqual(len(run.plan), 1)
        self.assertEqual(run.plan[0].choice.probe, "field2")
        scene = run.report["settings"]["exterior"]
        self.assertEqual(len(scene["common_chart_groups"]["metric"]), 1)
        self.assertTrue(all(v["orders"] is None for v in scene["residual_orders"]))

    def test_affine_kernel_and_balanced_limit(self):
        report = self.runs["response"].report
        self.assertEqual(
            report["identification"]["nullspace"], [["-3/25", "1", "0", "0"], ["0", "0", "0", "1"]]
        )
        self.assertEqual(report["identification"]["accessible"]["balanced"]["rank"], 1)
        self.assertEqual(report["minimum_readings"], 2)
        self.assertEqual(len(report["identical_profiles"]), 3)
        self.assertEqual(
            report["settings"]["balanced"]["residual_orders"][1]["orders"]["scalar"], None
        )
        self.assertEqual(
            report["settings"]["magnetic"]["residual_orders"][1]["orders"]["scalar"], 3
        )

    def test_precision_transition(self):
        data = compare.load(MODELS / "response.toml")
        for error, expected in (("29999/1000000", 1), ("3/100", 2)):
            data["probes"]["mass2"] = error
            self.assertEqual(len(compare.experiment(data).plan), expected)

    def test_dimension_five(self):
        report = self.runs["dimension"].report
        self.assertEqual(report["identification"]["nullspace"][0], ["0", "-3", "1", "0"])
        self.assertEqual(report["unseparated"], [["gravity", "maxwell"]])
        self.assertEqual(
            report["settings"]["electric"]["residual_orders"][-1]["orders"],
            {"metric": 2, "maxwell": 2, "scalar": None},
        )
