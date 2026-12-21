"""Cross-check the compiled search, parameter classification and physical examples."""

import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp

from physics_cas.__main__ import main
from physics_cas.discover import (
    discover,
    momentum_map,
    normal_form,
    operator,
    raw_residual,
    residual,
)
from physics_cas.family import analyze, independent_indices, parameter_shifts
from physics_cas.lean import generate
from physics_cas.model import (
    RADIUS_CONSTRAINT,
    Dimension,
    Model,
    m,
    parse_force,
    read_model,
    rho,
    vx,
    vy,
    x,
    y,
)

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
g, b, a = sp.symbols("g b a")
electric, gravity, magnetic = sp.symbols("electric gravity magnetic")


def load(name):
    return read_model(EXAMPLES / (name + ".toml"))


class ResearchTests(unittest.TestCase):
    def test_two_probes_resolve_the_radial_strengths(self):
        # Divide the actual force by m. The source strengths mu = GM and
        # eta = k_e Q are shared, while s = q/m belongs to the probe.
        mu, eta, s1, s2 = sp.symbols("mu eta s1 s2")
        fx, _ = load("fields").force
        radial = []
        for s in (s1, s2):
            acceleration = fx.subs({gravity: m * mu, electric: m * s * eta, magnetic: 0}) / m
            radial.append(sp.cancel(-acceleration / (x * rho**3)))
        response = sp.Matrix(radial).jacobian([mu, eta])
        self.assertEqual(response.det(), s1 - s2)
        self.assertEqual(response.subs(s2, s1).rank(), 1)
        self.assertEqual(response.rank(), 2)

    def test_indistinguishable_force_coefficients(self):
        model = load("fields")
        (shift,) = parameter_shifts(model)
        self.assertEqual(shift, {gravity: 1, electric: 1})
        epsilon = sp.Symbol("epsilon")
        for f in model.force:
            self.assertEqual(
                sp.expand(f.xreplace({p: p + epsilon * c for p, c in shift.items()}) - f), 0
            )
        self.assertEqual(parameter_shifts(load("quartic_family")), ())
        self.assertEqual(parameter_shifts(Model(*parse_force(["a*x", "b*x"]), 2, {})), ())
        linked = Model(
            *parse_force(["a*x*rho^2*x^2 + a*x*rho^2*y^2 - b*x", "0"], inverse_radius=True),
            2,
            {},
            True,
        )
        self.assertEqual(parameter_shifts(linked), ({a: 1, b: 1},))

    def test_compiled_columns_match_direct_differentiation(self):
        for name, degree, momenta in (
            ("drag", 4, False),
            ("central", 3, True),
            ("kepler", 4, True),
            ("fields", 3, False),
        ):
            model = replace(load(name), degree=degree)
            system = operator(model, momenta=momenta)
            subs = momentum_map(model) if momenta else {}
            # Rebuild the coefficient rows from independent SymPy differentiation.
            columns = [
                sp.Poly(residual(model.force, term.xreplace(subs)), *model.state).as_dict()
                for term in system.terms
            ]
            reference = {
                (power, i): sp.expand(coeff)
                for i, col in enumerate(columns)
                for power, coeff in col.items()
            }
            actual = {
                (system.row_powers[j], i): sp.expand(coeff)
                for (j, i), coeff in system.matrix.todok().items()
            }
            self.assertEqual(actual, reference, name)

    def test_kepler_relations(self):
        model = load("kepler")
        result = discover(model)
        self.assertEqual((result.monomials, result.nullity), (55, 4))
        self.assertEqual(len(independent_indices(model, result)), 3)
        e, h, ax, ay = result.invariants
        self.assertEqual(e, 2 * g * rho - m * vx**2 - m * vy**2)
        self.assertEqual(h, x * vy - y * vx)
        self.assertEqual(sp.expand(ax - g * rho * x + m * vy * h), 0)
        self.assertEqual(sp.expand(ay - g * rho * y - m * vx * h), 0)
        self.assertEqual(normal_form(ax**2 + ay**2 - g**2 + m * e * h**2), 0)
        self.assertNotEqual(raw_residual(model.force, ax), 0)
        self.assertEqual(residual(model.force, ax), 0)
        self.assertEqual(model.parameters[g], Dimension(1, 3, -2))
        self.assertEqual(generate(model, result.invariants), (EXAMPLES / "Kepler.lean").read_text())

    def test_radius_constraint_is_not_an_invariant_candidate(self):
        model = replace(load("kepler"), degree=4)
        result = discover(model)
        self.assertEqual(result.monomials, 124)
        self.assertEqual(len(independent_indices(model, result)), 3)
        self.assertEqual(normal_form(RADIUS_CONSTRAINT), 0)
        self.assertNotIn(x**2 * rho**2, operator(model).terms)
        self.assertFalse(any(normal_form(expr) == 0 for expr in result.invariants))

    def test_rank_witness_and_exceptional_branch(self):
        model = load("orbit_family")
        family = analyze(model, "b")
        self.assertEqual(family.generic.nullity, 2)
        self.assertEqual([case.value for case in family.branches], [0])
        self.assertEqual(family.branches[0].result, discover(load("kepler")))
        self.assertFalse(family.unresolved)
        self.assertEqual(len(family.rows), 53)
        minor = operator(model).matrix.extract(family.rows, family.columns).det(method="domain-ge")
        self.assertNotEqual(minor, 0)
        self.assertEqual(sp.expand(minor - family.minor), 0)
        self.assertEqual(minor.subs(b, 0), 0)

    def test_field_invariants_and_cancellation(self):
        model = load("fields")
        family = analyze(model, "magnetic")
        energy2, j2 = family.generic.invariants
        self.assertEqual(
            sp.expand(energy2 - m * (vx**2 + vy**2) - 2 * (electric - gravity) * rho), 0
        )
        self.assertEqual(j2, 2 * m * x * vy - 2 * m * y * vx + magnetic * x**2 + magnetic * y**2)
        self.assertNotEqual(residual(model.force, x * vy - y * vx), 0)
        (case,) = family.branches
        self.assertEqual((case.value, case.result.nullity), (0, 4))
        self.assertEqual(
            generate(model, family.generic.invariants), (EXAMPLES / "Fields.lean").read_text()
        )
        self.assertEqual(
            generate(case.model, case.result.invariants),
            (EXAMPLES / "Fields_case1.lean").read_text(),
        )
        (balance,) = analyze(model, "electric").branches
        self.assertEqual(balance.value, gravity)
        self.assertEqual(balance.result.nullity, 12)
        self.assertEqual(len(independent_indices(balance.model, balance.result)), 3)
        self.assertEqual(set(balance.model.parameters), {magnetic})

    def test_quartic_conditions(self):
        for name, values in (("quartic_family", [0, a]), ("isotropic_family", [0, a, 3 * a])):
            family = analyze(load(name), "b")
            self.assertEqual(family.generic.nullity, 1)
            self.assertEqual([case.value for case in family.branches], values)
            self.assertIn(2 * a, family.rejected)
            self.assertFalse(family.unresolved)
            for case in family.branches:
                self.assertEqual(len(independent_indices(case.model, case.result)), 2)
                for expr in case.result.invariants:
                    self.assertEqual(residual(case.model.force, expr), 0)

    def test_rational_branch_and_momentum_basis(self):
        model = Model(*parse_force(["-a*x", "-b*y - b*y"]), 2, {})
        cases = analyze(model, "b", momenta=True).branches
        self.assertEqual([case.value for case in cases], [0, a / 2])
        self.assertEqual(cases[-1].result.nullity, 4)
        self.assertTrue(cases[-1].result.momentum_basis)

    def test_grammar(self):
        with self.assertRaises(ValueError):
            parse_force("-g*x*rho^3", inverse_radius=True)
        with self.assertRaises(ValueError):
            parse_force(["-rho*x", "0"], inverse_radius=True)
        self.assertEqual(parse_force("-rho*x")[0], -sp.Symbol("rho") * x)
        with self.assertRaises(ValueError):
            analyze(load("kepler"), "unknown")

    def test_reports_and_unresolved_factors(self):
        with (
            TemporaryDirectory() as directory,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            path = Path(directory) / "report.json"
            proof = Path(directory) / "out.lean"
            args = ["--json", str(path)]
            self.assertEqual(
                main(
                    [
                        str(EXAMPLES / "orbit_family.toml"),
                        "--vary",
                        "b",
                        "--emit",
                        str(proof),
                        *args,
                    ]
                ),
                0,
            )
            report = json.loads(path.read_text())
            self.assertEqual([c["functional_rank"] for c in report["cases"]], [2, 3])
            self.assertEqual(report["cases"][1]["condition"], {"b": "0"})
            self.assertEqual(report["cases"][1]["status"], "SYMBOLIC")
            self.assertEqual(
                (proof.parent / "out_case1.lean").read_text(),
                (EXAMPLES / "Kepler.lean").read_text(),
            )
            self.assertEqual(main([str(EXAMPLES / "damped.toml"), "--vary", "gamma", *args]), 3)
            report = json.loads(path.read_text())
            self.assertTrue(report["family"]["unresolved_factors"])
            self.assertEqual(report["cases"][0]["status"], "NOT_FOUND")
            self.assertEqual(report["cases"][1]["functional_rank"], 1)
            self.assertEqual(main([str(EXAMPLES / "kepler.toml"), "--vary", "invalid"]), 1)
