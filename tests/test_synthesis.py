"""Falsification, identifiability, design, and end-to-end public experiments."""

import io
import json
import random
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from physics_cas import lab
from physics_cas.bands import Band, Region, Unbounded, dot
from physics_cas.decision import worst_case
from physics_cas.geometry import StaticLift
from physics_cas.library import Probe, compile_library
from physics_cas.synth import export_model, main, observe, replay
from physics_cas.synthesis import _cover, synthesize
from physics_cas.synthesis_lean import generate
from research.free_fall import calculate

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/synth"
REPORTS = ROOT / "reports/synth"


def load(name):
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text(encoding="utf-8"))


def scalar():
    return {
        "kind": "response",
        "variables": ["x"],
        "outputs": ["y"],
        "term": [{"name": "c", "vector": {"y": "1"}, "powers": {"x": [0, 1]}}],
        "observation": [{"name": "origin", "output": "y", "at": {"x": "0"}, "value": "1"}],
        "probe": [{"name": "trial", "output": "y", "at": {"x": "1"}, "tolerance": "1/4"}],
    }


class BandTests(unittest.TestCase):
    def test_contradiction_and_tampering(self):
        r = Region(2, [Band([1, 0], 0, 2), Band([0, 1], 1, 4), Band([1, 1], -3, 0)])
        self.assertIsNone(r.point)
        r.check_dual(r.contradiction, (0, 0), -1)
        with self.assertRaises(ArithmeticError):
            r.check_dual(r.contradiction, (0, 0), 0)
        with self.assertRaises(ArithmeticError):
            r.check_dual([-1] * 6, (0, 0), -1)
        with self.assertRaises(ValueError):
            r.project((1, 0))

    def test_degeneracies(self):
        self.assertEqual(Region(0, [Band([], 0, 0)]).point, ())
        self.assertIsNone(Region(0, [Band([], 1, 3)]).point)
        r = Region(3, [Band([2, -1, 0], -1, 3), Band([-2, 1, 0], 0, 0)])
        self.assertEqual(r.project([2, -1, 0]).hi.value, 0)
        self.assertEqual(r.project([0, 0, 0]).lo.value, 0)
        ray = r.project([0, 1, 0]).direction
        self.assertEqual(ray[1], 1)
        self.assertEqual(2 * ray[0], 1)
        with self.assertRaises(ValueError):
            Band([1.0], 1, 2)
        with self.assertRaises(ValueError):
            Band([1], 2, 1)

    def test_exact_projections_against_random_vertices(self):
        rng = random.Random(93281)
        for _ in range(55):
            bands = [Band((1, 0), -4, 5), Band((0, 1), -3, 3)]
            for _ in range(4):
                a, b, u, v = rng.choices(range(-5, 6), k=4)
                bands.append(Band((a, b), min(u, v), max(u, v)))
            region = Region(2, bands)
            witnesses = []
            for s, t in combinations(bands, 2):
                (a, b), (c, d) = s.row, t.row
                det = a * d - b * c
                if det:
                    for lo, hi in product((s.lo, s.hi), (t.lo, t.hi)):
                        xy = ((d * lo - b * hi) / det, (a * hi - c * lo) / det)
                        if all(m.lo <= dot(xy, m.row) <= m.hi for m in bands):
                            witnesses.append(xy)
            self.assertEqual(bool(witnesses), region.point is not None)
            if witnesses:
                direction = tuple(rng.choices(range(-3, 4), k=2))
                got = region.project(direction)
                expected = [dot(direction, xy) for xy in witnesses]
                self.assertEqual((got.lo.value, got.hi.value), (min(expected), max(expected)))

    def test_minimax_uses_same_readout_and_offset(self):
        region = Region(1, [Band([1], -5, 5)])
        probe = Probe("x", (sp.Integer(-2),), sp.Integer(7), sp.Rational(1, 3))
        w = worst_case(region, 0, probe)
        self.assertEqual(w.maximum.value, sp.Rational(1, 3))
        for theta in w.maximum.point:
            self.assertLessEqual(abs(-2 * theta + 7 - w.readout), probe.tolerance)
        self.assertIsInstance(
            worst_case(Region(1, []), 0, Probe("blind", (0,), 0, 0)).maximum, Unbounded
        )

    def test_exact_cover_is_not_greedy(self):
        self.assertEqual(_cover([0b111100, 0b110010, 0b001101]), (1, 2))
        self.assertEqual(_cover([0, 0]), ())
        self.assertEqual(_cover([3, 3, 3]), (0,))


class SynthesisTests(unittest.TestCase):
    def test_all_supports_against_brute_force(self):
        data = load("orbit")
        for readings in [[], ["neutral_inner=-3"], ["neutral_inner=-3", "neutral_outer=-1"]]:
            spec = observe(data, readings)
            lib = compile_library(spec)
            result = synthesize(spec).report
            feasible = []
            for mask in range(1 << len(lib.names)):
                ix = [i for i in range(len(lib.names)) if mask & (1 << i)]
                A = sp.Matrix(
                    len(lib.bands), len(ix), lambda i, j, lib=lib, ix=ix: lib.bands[i].row[ix[j]]
                )
                rhs = sp.Matrix([b.lo for b in lib.bands])
                if A.rank() == A.row_join(rhs).rank():
                    feasible.append(frozenset(lib.names[i] for i in ix))
            self.assertEqual(result["supports"]["compatible"], len(feasible))
            self.assertEqual(
                {s for s in feasible if not any(t < s for t in feasible)},
                {frozenset(m["support"]) for m in result["minimal"]},
            )
            self.assertLess(result["supports"]["tested"], 64)
        self.assertEqual(len(data["probe"]), 3)

    def test_falsify_all_shortest_laws(self):
        data = load("orbit")
        run = synthesize(data)
        report = run.report
        self.assertEqual(len(report["minimal"]), 4)
        self.assertEqual(report["full"]["coefficient_ranges"][-2:], [["0", "0"]] * 2)
        self.assertEqual(report["design"]["minimum_pair_cover"], ["neutral_inner"])
        self.assertEqual(report["design"]["independent_probes"], ["neutral_inner", "neutral_outer"])
        self.assertEqual(report["full"]["predictions"]["same_charge"], ["-10/27"] * 2)
        self.assertEqual(report["full"]["predictions"]["neutral_inner"], [None, None])
        self.assertEqual(
            {m["predictions"]["neutral_inner"][0] for m in report["minimal"]},
            {"0", "2", "-2", "-4"},
        )
        next_run = synthesize(observe(data, ["neutral_inner=-3"])).report
        self.assertEqual(len(next_run["minimal"]), 4)
        self.assertTrue(all(len(m["support"]) == 3 for m in next_run["minimal"]))
        self.assertFalse(next_run["full"]["identified"])
        with self.assertRaisesRegex(ValueError, "однозначно"):
            export_model(report)
        self.assertTrue(tomllib.loads(export_model(report, 1))["rates"])

    def test_recovered_law_matches_independent_geometry(self):
        data = observe(load("orbit"), ["neutral_inner=-3", "neutral_outer=-1"])
        run = synthesize(data)
        self.assertEqual(run.full.region.point, (5, -1, -2, 0, 0, 0))
        source = export_model(run.report, degree=2, extra=["1/r", "1/r^2"])
        flow = lab.experiment(tomllib.loads(source))
        x, y, vx, vy = flow.flow.state.variables
        s = sp.Symbol("s")
        r = sp.sqrt(x * x + y * y)
        lift = StaticLift((x, y), -5 / r + 1 / r**2, 1 / r, [0, 0], 2)
        independent = lift.reduce((vx, vy), s)
        for a, b in zip(flow.flow.rates[2:], independent.acceleration):
            self.assertTrue(flow.flow.state.zero(a - b))
        self.assertEqual(flow.report["search"]["functional_rank"], 2)

    def test_conservation_is_identity_for_all_parameters(self):
        data = {
            "kind": "flow",
            "variables": ["x"],
            "parameters": ["p"],
            "conserve": ["x"],
            "baseline": {"x": "1"},
            "term": [{"name": "c", "vector": {"x": "p"}}],
        }
        self.assertEqual(synthesize(data).report["status"], "INCONSISTENT")

    def test_structural_aliases(self):
        data = scalar()
        data["term"].append({"name": "alias", "vector": {"y": "x+x"}})
        report = synthesize(data).report
        self.assertEqual(report["structural_kernel"], [["0", "-2", "1"]])
        self.assertEqual(report["design"]["remaining_unbounded_dimensions"], 1)
        self.assertEqual(len(report["full"]["kernel"]), 2)

    def test_contradiction(self):
        data = scalar()
        data["observation"].append(
            {"name": "conflict", "at": {"x": "0"}, "output": "y", "value": "2"}
        )
        r = synthesize(data)
        self.assertEqual(r.report["status"], "INCONSISTENT")
        self.assertIn("contradiction", r.report)
        self.assertNotIn("minimal", r.report)
        self.assertIn("linear_combination", generate(r))

    def test_boundary_touch_is_not_separation(self):
        data = scalar()
        data["observation"][0]["at"]["x"] = "1"
        data["probe"][0]["at"]["x"] = "3/2"
        r = synthesize(data).report
        self.assertEqual(r["design"]["unseparated_pairs"], [[1, 2]])
        self.assertEqual(r["design"]["minimum_pair_cover"], [])
        r = synthesize(observe(data, ["trial=5/4"])).report
        self.assertEqual(len(r["minimal"]), 2)

    def test_target_with_unbounded_directions(self):
        data = scalar()
        data["target"] = "c_xp1"
        r = synthesize(data).report["minimax"]
        self.assertIsNone(r["initial_width"])
        self.assertEqual(r["probes"]["trial"]["worst_width"], "1/2")
        self.assertEqual(r["common_error_frontier"][0]["slope"], "2")
        updated = synthesize(observe(data, ["trial=1"])).report
        self.assertNotIn("minimax", updated)
        self.assertEqual(updated["full"]["coefficient_ranges"][1], ["-1/4", "1/4"])
        data["probe"][0]["at"]["x"] = "0"
        r = synthesize(data).report["minimax"]
        self.assertEqual(r["best_finite"], [])
        self.assertEqual(r["common_error_frontier"], [])

    def test_preserve_cancelled_denominator(self):
        data = {
            "kind": "flow",
            "variables": ["x"],
            "term": [{"name": "c", "vector": {"x": "x/x"}}],
            "observation": [{"name": "test", "at": {"x": "1"}, "output": "x", "value": "1"}],
        }
        spec = tomllib.loads(export_model(synthesize(data).report))
        self.assertEqual(lab.compute(spec)["nonzero"], ["x"])
        data["observation"][0]["at"]["x"] = "0"
        with self.assertRaisesRegex(ValueError, "области"):
            synthesize(data)

    def test_reject_bad_data_and_unsupported_radicals(self):
        for patch in [
            {"variables": ["x", "x"]},
            {"extra": []},
            {"target": "absent"},
            {"probe": [{}]},
            {"term": []},
            {"conserve": ["x"]},
            {"term": [{"name": "x", "vector": {"y": "1"}}]},
            {"term": [{"name": "h", "vector": {"y": "__import__('os')"}}]},
            {"term": [{"name": "h", "vector": {"y": "1"}, "powers": {"x": [1, 1]}}]},
        ]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                synthesize(scalar() | patch)
        data = load("orbit")
        data["observation"][0]["at"]["y"] = "1"
        self.assertEqual(synthesize(data).report["status"], "UNRESOLVED")
        data["observation"][0]["at"].update(x="0", y="0")
        with self.assertRaises(ValueError):
            synthesize(data)

    def test_minimax_and_calibrations(self):
        free = load("free_fall")
        run = synthesize(free)
        self.assertEqual(run.report["minimal"][0]["support"], [])
        self.assertEqual(len(run.widths), 45)
        plan = run.report["minimax"]
        self.assertEqual(plan["best_finite"], ["Li-Ti"])
        self.assertEqual(plan["initial_width"], "12421120/42131")
        self.assertEqual(
            [s["best_inside"] for s in plan["common_error_frontier"][:-1]],
            [["Be-Li"], ["Al-Li"], ["Li-Ti"], ["Cs-Li"]],
        )
        checks = calculate()
        self.assertEqual(checks, json.loads((REPORTS / "sensitivity.json").read_text()))
        self.assertNotEqual(
            checks["alloy_contrast"]["initial_width"],
            checks["elemental_approximation"]["initial_width"],
        )

    def test_public_artifacts(self):
        for name, source, readings in [
            ("free_fall", "free_fall", []),
            ("orbit", "orbit", []),
            ("first_probe", "orbit", ["neutral_inner=-3"]),
            ("recovered", "orbit", ["neutral_inner=-3", "neutral_outer=-1"]),
        ]:
            with self.subTest(name=name):
                run = replay(REPORTS / f"{name}.json")
                self.assertEqual(run.report["input"], observe(load(source), readings))
                self.assertEqual(generate(run), (EXAMPLES / f"{name}.lean").read_text())
        run = lab.replay(REPORTS / "integrals.json")
        self.assertEqual(run.report["input"], load("recovered"))
        self.assertEqual(run.certificate(), (EXAMPLES / "integrals.lean").read_text())

    def test_cli_tampering(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            path = Path(tmp) / "test.json"
            self.assertEqual(main([str(EXAMPLES / "orbit.toml"), "--json", str(path)]), 0)
            self.assertEqual(main(["--replay", str(path)]), 0)
            data = json.loads(path.read_text())
            data["minimal"][0]["point"][0] = "0"
            path.write_text(lab.encode(data))
            self.assertEqual(main(["--replay", str(path)]), 1)
            self.assertEqual(main([str(EXAMPLES / "orbit.toml"), "--observe", "missing=1"]), 1)
