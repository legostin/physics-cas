"""Checks of polynomial jets, local conservation, inverse actions and the source scan."""

import io
import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import sympy as sp

from physics_cas import field
from physics_cas.identities import Unresolved
from physics_cas.jets import Jets, Shell, split
from physics_cas.lab import encode
from research import field_checks, field_models

ROOT = Path(__file__).resolve().parents[1]
MODELS = ROOT / "examples" / "field"
REPORTS = ROOT / "reports" / "field"


def model(name):
    return tomllib.loads((MODELS / f"{name}.toml").read_text())


def wave(**changes):
    return model("wave") | changes


class FieldTests(unittest.TestCase):
    def setUp(self):
        self.jets = Jets(sp.symbols("t x"), sp.symbols("u v"))
        self.u, self.v = self.jets.fields

    def test_commuting_total_derivatives(self):
        D = self.jets.D
        f = self.u**2 * D(self.v, 1)
        self.assertEqual(sp.expand(D(D(f, 1), 0) - D(D(f, 0), 1)), 0)
        self.assertEqual(D(D(D(self.u, 0), 1), 0), sp.Symbol("u_t_t_x"))
        with self.assertRaises(Unresolved):
            D(sp.Symbol("u_t_t_x"), 1)

    def test_sparse_parameter_split(self):
        u, v, a, b = sp.symbols("u v a b")
        self.assertEqual(
            split(self.jets, (a + b) * u * v + a * v**2 - 3), {u * v: a + b, v**2: a, sp.S.One: -3}
        )

    def test_boundary_change_leaves_euler_equations(self):
        D = self.jets.D
        u, v = self.u, self.v
        boundary = D(u, 0) * D(v, 1) - D(u, 1) * D(v, 0)
        self.assertEqual(self.jets.euler(boundary), (0, 0))
        self.assertEqual(self.jets.euler(D(u**2 * v, 1)), (0, 0))

    def test_kg_noether_and_search(self):
        run = field.experiment(wave())
        search = run.report["search"]
        self.assertEqual(run.report["equations"], {"u": "-m**2*u - u_t_t + u_x_x"})
        self.assertEqual((len(search["columns"]), search["rank"]), (18, 14))
        self.assertEqual(len(search["identically_divergence_free"]), 2)
        translations, energy, momentum = run.balances
        for i, balance in enumerate((energy, momentum)):
            for J, T in zip(balance.currents[0], translations.currents[i], strict=True):
                self.assertEqual(sp.expand(J - 2 * (-1) ** i * T), 0)

    def test_only_off_shell_curl(self):
        spec = wave(degree=0, current=[{"name": "curl", "rows": [["u_x", "-u_t"]]}])
        run = field.experiment(spec)
        self.assertEqual(run.report["status"], "NO_CURRENT")
        self.assertEqual(run.report["search"]["identically_divergence_free"], [["1"]])
        with self.assertRaises(ValueError):
            run.certificate()

    def test_no_independent_weight_per_component(self):
        # Each law alone can vanish on shell, but the two rows demand incompatible ratios.
        spec = wave(
            degree=0,
            lagrangian="(u_t^2-u_x^2)/2",
            current=[
                {"name": "time", "rows": [["u_t", "0"], ["u_t", "0"]]},
                {"name": "space", "rows": [["0", "u_x"], ["0", "2*u_x"]]},
            ],
        )
        self.assertEqual(field.experiment(spec).report["status"], "NO_CURRENT")

    def test_independent_euler_and_translation_domains(self):
        data = wave(lagrangian="u_t^4 - u_x^2")
        self.assertEqual(field.experiment(data).report["status"], "UNRESOLVED")
        self.assertEqual(field.experiment(data | {"degree": 0}).report["status"], "SYMBOLIC")
        with self.assertRaises(Unresolved):
            Shell(self.jets, (sp.S.Zero, sp.S.Zero))

    def test_scan_rebuilds_on_zero_parameter(self):
        data = wave(degree=1, scan_zero=True, translations=False)
        run = field.experiment(data)
        self.assertEqual(run.report["status"], "NO_CURRENT")
        (massless,) = run.cases
        self.assertEqual(massless.report["input"]["fixed"], {"m": "0"})
        self.assertEqual(len(massless.balances), 1)
        self.assertNotIn("p_m", massless.certificate())

    def test_non_coordinate_exceptional_set(self):
        run = field.experiment(
            wave(lagrangian="(u_t^2-u_x^2-(m-1)*u^2)/2", degree=1, scan_zero=True)
        )
        self.assertEqual(run.report["status"], "UNRESOLVED")
        self.assertEqual(run.report["scan"]["unresolved"], [{"zero": [], "factor": "m - 1"}])

    def test_parameter_in_principal_part(self):
        run = field.experiment(wave(lagrangian="(m*u_t^2-u_x^2)/2", degree=1, scan_zero=True))
        self.assertEqual(run.report["search"]["minor_factors"], ["m"])
        self.assertIn("currentConstraints", run.certificate())
        self.assertEqual(run.cases[0].report["search"]["pivots"], ["u_x_x"])

    def test_coupled_kinetic_matrix(self):
        for terms in (
            "u_t^2+v_t^2+2*a*u_t*v_t",
            "u_t^2+a*v_t^2+2*b*u_t*v_t",
            "(1+a^2)*u_t^2+(a+b)*v_t^2",
        ):
            spec = wave(
                fields=["u", "v"],
                parameters=["a", "b"],
                degree=1,
                translations=False,
                lagrangian=f"({terms}-u_x^2-v_x^2)/2",
            )
            run = field.experiment(spec)
            self.assertEqual(len(run.balances), 2)
            self.assertIn("Generated.currentConstraints", run.certificate())
            for b in run.balances:
                for q in b.multipliers[0]:
                    self.assertFalse(q.as_numer_denom()[1].free_symbols)

    def test_gauge_obstruction_and_fit(self):
        data = model("proca")
        self.assertEqual(field.experiment(data).report["status"], "FAILED_IDENTITIES")
        self.assertEqual(field.experiment(data | {"fixed": {"m": "0"}}).report["defects"], ["0"])
        self.assertEqual(field.experiment(data | {"solve": ["m"]}).report["status"], "UNRESOLVED")
        spec = data | {"lagrangian": data["lagrangian"].replace("m^2", "m"), "solve": ["m"]}
        self.assertEqual(field.experiment(spec).report["fit"]["parameters"], {"m": "0"})
        bad = spec | {"lagrangian": "At^2 + m*Ax^2"}
        self.assertEqual(field.experiment(bad).report["status"], "INCONSISTENT_GENERIC")

    def test_invalid_input(self):
        patches = [
            {"let": {"U": "V", "V": "U"}},
            {"let": {"u_x": "1"}},
            {"let": {"m": "1"}},
            {"lagrangian": "t*u"},
            {"lagrangian": "u/u"},
            {"lagrangian": "u_t_t"},
            {"fields": ["u_x"]},
            {"parameters": ["u_t"]},
            {"fixed": {"m": "u"}},
            {"solve": ["m"]},
            {"solve": ["m"], "fixed": {"m": "1"}},
            {"solve": ["m"], "gauge": [{"u": ["m", "0", "0"]}]},
            {"gauge": [{"u": ["0", "0", "0"]}]},
            {"gauge": [{"z": ["1", "0", "0"]}]},
            {"degree": True},
            {"other": 3},
            {"scan_zero": "true"},
            {"translations": 3},
            {"current": [{"name": "A", "rows": [["u"]]}]},
            {"current": [{"name": "A", "rows": [["u", "0"], ["0", "u"]]}]},
        ]
        for spec in patches:
            with self.subTest(patch=spec), self.assertRaises((ValueError, TypeError)):
                field.experiment(wave(**spec))

    def test_alias_order_and_tampering(self):
        spec = wave(let={"B": "u^2", "A": "m^2*B"}, lagrangian="(u_t^2-u_x^2-A)/2")
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "result.json"
            report = field.experiment(spec).report
            path.write_text(encode(report))
            self.assertEqual(field.replay(path).report, report)
            changed = json.loads(path.read_text())
            changed["search"]["rank"] -= 1
            path.write_text(encode(changed))
            with self.assertRaisesRegex(ValueError, "расходится"):
                field.replay(path)

    def test_cli_failure_and_replay(self):
        src = str(MODELS / "proca.toml")
        with redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
            self.assertEqual(field.main([src]), 2)
            self.assertEqual(field.main(["--replay", str(REPORTS / "proca.json")]), 0)
            self.assertEqual(field.main([src, "--case", "1"]), 1)
            self.assertEqual(field.main([src, "--verify"]), 1)


class CoupledTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.run_matter = field.replay(REPORTS / "matter.json")

    def test_component_models_and_published_sources(self):
        for name, data in field_models.models().items():
            self.assertEqual(field_models.dump(data), (MODELS / f"{name}.toml").read_text())
        for name in ("wave", "proca", "spin2", "matter"):
            run = self.run_matter if name == "matter" else field.replay(REPORTS / f"{name}.json")
            self.assertEqual(model(name), run.report["input"])
            if name != "proca":
                self.assertEqual(run.certificate(), (MODELS / f"{name}.lean").read_text())
        for i, case in enumerate(self.run_matter.cases, 1):
            self.assertEqual(case.certificate(), (MODELS / f"matter_{i}.lean").read_text())

    def test_reconstruct_massless_spin_two(self):
        run = field.experiment(model("spin2"))
        self.assertEqual(
            run.report["fit"]["parameters"], {"a": "-1", "b": "1", "c": "-1/2", "d": "0", "f": "0"}
        )
        self.assertEqual(run.report["defects"], ["0"] * 4)
        self.assertEqual(len(run.equations), 10)

    def test_gauge_selection_and_exceptional_strata(self):
        run = self.run_matter
        self.assertEqual(
            run.report["fit"]["parameters"], {"a": "e", "b": "e**2", "c": "0", "d": "0"}
        )
        self.assertEqual(run.report["scan"]["unresolved"], [])
        self.assertEqual(
            [case["zero"] for case in run.report["scan"]["cases"]], [["e"], ["k"], ["e", "k"]]
        )
        self.assertEqual([len(c.balances) for c in (run, *run.cases)], [1, 2, 2, 3])
        self.assertEqual(run.witness.determinant, -128 * sp.Symbol("e") * sp.Symbol("k"))
        self.assertEqual(run.report["search"]["coefficient_rows"], 410)
        self.assertEqual(run.report["search"]["rank"], 8)
        self.assertEqual(
            run.report["search"]["basis"][0]["weights"],
            ["4", "1", "4", "-2", "2*m**2", "4", "-2", "2*n**2", "2*k"],
        )

    def test_unequal_source_or_missing_contact(self):
        # Hold the EM and singlet coefficients at one, double the charged sector.
        e, k, m, n = sp.symbols("e k m n")
        matrix = self.run_matter.witness.matrix
        wrong = sp.Matrix([4, 1, 8, -4, 4 * m**2, 4, -2, 2 * n**2, 2 * k])
        self.assertIn(-4 * e, matrix * wrong)
        incomplete = sp.Matrix([4, 1, 4, -2, 2 * m**2, 4, -2, 2 * n**2, 0])
        self.assertIn(-4 * k, matrix * incomplete)

    def test_independent_physics_controls(self):
        actual = field_checks.calculate()
        self.assertEqual(sum(actual["checks"].values()), 152)
        self.assertEqual(encode(actual), (REPORTS / "coupling.json").read_text())
