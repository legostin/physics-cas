"""Action, symmetry and parameter searches, including singular and gauge controls."""

import io
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import sympy as sp

from physics_cas import lab, synth
from physics_cas.identities import Flow, State
from physics_cas.variational import Action, noether, recover
from research import micz

ROOT = Path(__file__).resolve().parents[1]
MODELS = ROOT / "examples" / "action"
REPORTS = ROOT / "reports" / "action"
x, y, vx, vy, B = sp.symbols("x y vx vy B")
PLANE = State((x, y, vx, vy))
FREE = Flow(PLANE, (vx, vy, 0, 0))


def load(name, directory=MODELS):
    return tomllib.loads((directory / f"{name}.toml").read_text())


class VariationTests(unittest.TestCase):
    def test_variable_mass(self):
        run = lab.experiment(
            {"kind": "lagrangian", "variables": ["x"], "lagrangian": "(1+x^2)*vx^2/2"}
        )
        self.assertEqual(run.flow.rates, (vx, -x * vx**2 / (1 + x**2)))
        self.assertEqual(run.action.determinant, 1 + x**2)
        self.assertEqual(run.action.bracket(x, run.action.momentum[0]), 1)
        self.assertTrue(run.flow.state.zero(run.flow.derivative(run.action.energy)))
        self.assertEqual(run.report["action"]["symmetries"], [])

    def test_noether_boundary_is_needed(self):
        run = lab.experiment(load("magnetic"))
        a = run.action
        self.assertEqual(len(noether(a, 0, 0)), 1)
        self.assertEqual(len(noether(a, 0, 1)), 2)
        self.assertEqual(a.bracket(vx, vy), B)
        self.assertEqual(a.bracket(*a.momentum), 0)
        self.assertEqual(a.bracket(*run.integrals[1:3]), B)
        self.assertEqual(run.report["action"]["closure"], "ESSENTIAL_CONSTANTS")

    def test_gauge_change(self):
        inv = lab.experiment(load("magnetic"))
        direct = lab.experiment(load("symmetric"))
        detail = inv.report["action"]
        self.assertEqual(
            (detail["basis_size"], len(detail["null"]), len(detail["representatives"])), (14, 5, 1)
        )
        self.assertEqual(inv.flow.rates, direct.flow.rates)
        self.assertEqual(inv.action.energy, direct.action.energy)
        delta = Action(PLANE, inv.action.lagrangian - direct.action.lagrangian)
        self.assertTrue(delta.is_null())
        self.assertEqual(sp.expand(delta.lagrangian - inv.flow.derivative(B * x * y / 2)), 0)
        self.assertEqual(direct.report["action"]["closure"], "ESSENTIAL_CONSTANTS")

    def test_angular_form_is_locally_null(self):
        self.assertTrue(Action(PLANE, (x * vy - y * vx) / (x * x + y * y)).is_null())
        self.assertFalse(Action(PLANE, x * vy - y * vx).is_null())

    def test_multiple_classes_including_singular(self):
        result = recover(FREE, 2)
        self.assertEqual(len(result.representatives), 3)
        self.assertEqual(result.selected.hessian, sp.eye(2))
        self.assertEqual(result.status, "REGULAR")

    def test_regular_combination_beyond_preferred_choices(self):
        # The diagonal part and the sum (vx+vy)^2 are both singular.
        result = recover(FREE, 0, [vx**2, 2 * vx * vy + vy**2])
        self.assertEqual(result.status, "REGULAR")
        self.assertEqual(result.selected.determinant, -1)
        self.assertEqual(result.selected.flow.rates, FREE.rates)

    def test_empty_null_and_singular_results(self):
        self.assertEqual(recover(FREE, 0, [x**2]).status, "EMPTY")
        drag = lab.experiment(load("drag"))
        self.assertEqual(drag.report["status"], "NO_REGULAR_ACTION")
        self.assertEqual(drag.report["action"]["status"], "ONLY_NULL")
        with self.assertRaises(ValueError):
            drag.certificate()
        result = recover(Flow(PLANE, (vx, vy, -vx, 0)), 2)
        self.assertEqual(result.status, "SINGULAR_ONLY")
        self.assertEqual(result.representatives, (vy**2,))
        self.assertIsNone(result.selected)

    def test_invalid_inputs(self):
        for opts in (
            {"degree": -1},
            {"extra": ["x"]},
            {"boundaries": ["vx"]},
            {"boundaries": ["x"]},
            {"unknown": 1},
            {"point_degree": True},
        ):
            with self.subTest(options=opts), self.assertRaises(ValueError):
                lab.compute(load("magnetic") | {"action": opts})
        for data in (
            load("symmetric") | {"lagrangian": "x*vy"},
            load("symmetric") | {"action": {"degree": 2}},
            load("magnetic") | {"rates": ["vy", "vx", "0", "0"]},
            load("magnetic") | {"radius": ["vx", "vy"]},
        ):
            with self.subTest(data=data), self.assertRaises(ValueError):
                lab.compute(data)
        with self.assertRaises(ValueError):
            Action(PLANE, x * vy).bracket(x, y)

    def test_direct_fit_and_rebuild(self):
        data = {
            "kind": "lagrangian",
            "variables": ["x", "y"],
            "parameters": ["a", "b"],
            "solve": ["b"],
            "lagrangian": "(vx^2+vy^2-a*x^2-b*y^2)/2",
            "conserve": ["x*vy-y*vx"],
        }
        run = lab.experiment(data)
        self.assertEqual(run.report["fit"]["parameters"], {"b": "a"})
        self.assertEqual(run.report["action"]["closure"], "LINEAR")
        self.assertEqual(len(run.report["action"]["symmetries"]), 1)
        self.assertNotIn("p_b", run.certificate())

    def test_metric_and_lift(self):
        for name, terms in [
            ("hyperbolic", ["vx^2/y^2", "vy^2/y^2"]),
            ("point_lift", ["1/r", "1/r^2"]),
        ]:
            data = load(name, MODELS.parent / "lab")
            run = lab.experiment(data | {"action": {"extra": terms}})
            self.assertEqual(run.report["action"]["status"], "REGULAR")
            for v, w in zip(run.flow.rates, run.action.flow.rates, strict=True):
                self.assertTrue(run.flow.state.zero(v - w))

    def test_synthesis_export(self):
        source = synth.replay(ROOT / "reports/synth/recovered.json").report
        actual = synth.export_model(source, action_degree=2, action_extra=["1/r", "1/r^2"])
        self.assertEqual(actual, (MODELS / "recovered.toml").read_text())
        with self.assertRaises(ValueError):
            synth.export_model(source, action_extra=["x"])
        run = lab.experiment(tomllib.loads(actual))
        r = sp.sqrt(x * x + y * y)
        self.assertTrue(
            run.flow.state.zero(
                run.action.lagrangian - (vx**2 + vy**2) / 2 - (5 - sp.Symbol("s")) / r + 1 / r**2
            )
        )


class BranchTests(unittest.TestCase):
    def setUp(self):
        self.scalar = {
            "kind": "flow",
            "variables": ["x"],
            "parameters": ["b"],
            "degree": 1,
            "vary": "b",
            "rates": ["b*x"],
        }

    def test_zero_field_specialization(self):
        run = lab.experiment(self.scalar)
        self.assertEqual(run.integrals, ())
        self.assertEqual(run.branches[0].integrals, (x,))
        self.assertEqual(run.branches[0].flow.rates, (0,))

    def test_irreducible_factor_stays_open(self):
        run = lab.experiment(self.scalar | {"rates": ["(b^2-2)*x"]})
        self.assertEqual(run.report["status"], "UNRESOLVED")
        self.assertEqual(run.report["family"]["unresolved"], ["b**2 - 2"])
        self.assertFalse(run.branches)

    def test_specialization_must_respect_original_domain(self):
        run = lab.experiment(self.scalar | {"rates": ["b^2*x/b"]})
        self.assertFalse(run.branches)
        self.assertEqual(run.report["family"]["excluded"], ["0"])

    def test_invalid_family(self):
        for patch in (
            {"degree": 0},
            {"vary": "c"},
            {"rates": ["x"]},
            {"rates": ["x/b"]},
            {"solve": ["b"]},
            {"extra": ["b*x^2"]},
        ):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                lab.compute(self.scalar | patch)

    def test_rank_drop_rechecked(self):
        run = lab.replay(REPORTS / "monopole.json")
        f = run.report["family"]
        self.assertEqual(run.report["search"]["basis_size"], 97)
        self.assertEqual(f["generic_rank"], 93)
        self.assertEqual(f["rejected"], [{"value": "0", "nullity": 4}])
        self.assertEqual(f["branches"][0]["value"], "g**2")
        self.assertEqual(run.report["search"]["functional_rank"], 4)
        (tuned,) = run.branches
        self.assertEqual(len(tuned.integrals), 7)
        self.assertEqual(tuned.report["search"]["functional_rank"], 5)
        self.assertEqual(tuned.certificate(), (MODELS / "monopole_special.lean").read_text())
        self.assertNotIn("p_h", tuned.certificate())

    def test_monopole_identification(self):
        actual = micz.calculate()
        self.assertEqual(sum(actual["identities_checked"].values()), 67)
        self.assertEqual(actual["determinant"], "2*g**3")
        self.assertEqual(lab.encode(actual), (REPORTS / "identification.json").read_text())

    def test_removable_constant(self):
        detail = lab.replay(REPORTS / "monopole_chart.json").report["action"]
        self.assertEqual(detail["closure"], "SHIFTED_LINEAR")
        self.assertEqual([s["shift"] for s in detail["symmetries"]], ["-g", "0", "0"])
        self.assertTrue(all(b["constant"] == "0" for b in detail["brackets"]))

    def test_published_reports_and_sources(self):
        for path in sorted(MODELS.glob("*.toml")):
            with self.subTest(example=path.stem):
                run = lab.replay(REPORTS / f"{path.stem}.json")
                self.assertEqual(load(path.stem), run.report["input"])
                if path.stem != "drag":
                    self.assertEqual(run.certificate(), path.with_suffix(".lean").read_text())

    def test_negative_exit_and_invalid_branch(self):
        src = str(MODELS / "drag.toml")
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(lab.main([src]), 2)
            self.assertEqual(lab.main([src, "--branch", "1"]), 1)
