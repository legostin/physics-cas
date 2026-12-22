"""Generic experiments, independent physics checks, and report integrity tests."""

import io
import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import sympy as sp

from physics_cas.expressions import Expressions
from physics_cas.geometry import Metric, StaticLift
from physics_cas.identities import Flow, State
from physics_cas.lab import compute, encode, experiment, main, replay

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples" / "lab"
REPORTS = ROOT / "reports" / "lab"


def load(name):
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text(encoding="utf-8"))


def scalar(rate, **options):
    return {"kind": "flow", "variables": ["x"], "parameters": ["a", "b"], "rates": [rate]} | options


class SearchTests(unittest.TestCase):
    def test_large_radial_rendering_avoids_polynomial_factorization(self):
        x, y, z, vx, vy, vz, g, mu, r = sp.symbols("x y z vx vy vz g mu r")
        radius2 = x**2 + y**2 + z**2
        state = State((x, y, z, vx, vy, vz), radius2)
        rate = (g * (vy * z - vz * y) - mu * x) / sp.sqrt(radius2) ** 3
        with mock.patch("physics_cas.identities.sp.factor", side_effect=AssertionError):
            named = state.compact(rate)
        self.assertEqual(named, (g * (vy * z - vz * y) - mu * x) / r**3)
        self.assertEqual(named.subs(r, sp.sqrt(radius2)), rate)

    def test_language(self):
        x, y = sp.symbols("x y")
        env = Expressions((x, y), (x, y))
        self.assertEqual(
            env.parse("x^2 + 1/3 - r^-1"), x**2 + sp.Rational(1, 3) - 1 / sp.sqrt(x * x + y * y)
        )
        for expr in (
            "eval('1')",
            "x.is_zero",
            "x[0]",
            "1.0",
            "True",
            "x**y",
            "y**13",
            "unknown",
            "1/(x-x)",
            "x<y",
            "(((x^12)^12)^12)",
            1,
        ):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                env.parse(expr)

    def test_invalid_specs(self):
        for patch in [
            {"variables": ["x", "x"]},
            {"variables": ["_x"]},
            {"parameters": ["x"]},
            {"solve": ["z"]},
            {"vacuum": True},
            {"degree": True},
            {"degree": 9},
            {"extra": ["1"]},
            {"radius": ["x"]},
            {"solve": ["a"]},
            {"conserve": ["a*x"], "solve": ["a"]},
            {"degree": 1, "extra": ["x"]},
            {"rates": ["0", "1"]},
        ]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                compute(scalar("0", **patch))
        for patch in [
            {"scale": "0"},
            {"charge_mass": "x"},
            {"parameters": ["B", "k", "alpha", "fiber"]},
            {"vector": ["0"]},
        ]:
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                compute(load("magnetic_obstruction") | patch)

    def test_cancellation_does_not_extend_domain(self):
        self.assertEqual(compute(scalar("(x-1)/(x-1)"))["nonzero"], ["x - 1"])
        with self.assertRaisesRegex(ValueError, "области"):
            compute(scalar("a*a/a", conserve=["x"], solve=["a"]))

    def test_inverse_statuses(self):
        def fit_rate(rate, unknowns=("a",)):
            return compute(scalar(rate, conserve=["x"], solve=list(unknowns)))

        report = fit_rate("1+a*b")
        self.assertEqual(report["fit"]["parameters"], {"a": "-1/b"})
        self.assertEqual(report["nonzero"], ["b"])
        report = fit_rate("a+b", ("a", "b"))
        self.assertEqual(report["fit"]["free"], ["b"])
        self.assertEqual(report["fit"]["status"], "FAMILY")
        self.assertEqual(report["rates"], {"x": "0"})
        self.assertEqual(fit_rate("0")["fit"]["rank"], 0)
        self.assertEqual(fit_rate("a*x+1")["status"], "INCONSISTENT_GENERIC")
        self.assertEqual(fit_rate("a^2-1")["status"], "UNRESOLVED")
        self.assertEqual(fit_rate("1/a")["status"], "UNRESOLVED")

    def test_zero_flow_and_empty_kernel(self):
        self.assertEqual(compute(scalar("0", degree=2))["search"]["functional_rank"], 1)
        self.assertEqual(compute(scalar("x", degree=2))["search"]["invariants"], [])
        with self.assertRaises(ValueError):
            experiment(scalar("x", degree=2)).certificate()

    def test_radius_basis_dependence_and_derivative(self):
        x, y = sp.symbols("x y")
        r = sp.sqrt(x * x + y * y)
        state = State((x, y), r**2)
        flow = Flow(state, (-y, x))
        self.assertTrue(state.zero(flow.derivative(1 / r)))
        self.assertFalse(state.zero(flow.derivative(y / r)))
        with self.assertRaises(ValueError):
            flow.discover(2, [r**2])
        with self.assertRaises(ValueError):
            flow.discover(0, [x / r**2, y / r**2, (x + y) / r**2])
        self.assertEqual(flow.discover(2, [1 / r]).independent, (1,))

    def test_rotational_recovery(self):
        report = compute(load("restore_rotation"))
        self.assertEqual(report["fit"]["parameters"], {"b": "a", "damping": "0"})
        self.assertEqual(report["remaining_residuals"], {})
        self.assertEqual(report["search"]["functional_rank"], 3)
        self.assertEqual(len(report["search"]["invariants"]), 4)

    def test_quadratic_system(self):
        run = experiment(load("quadratic_flow"))
        self.assertEqual(run.report["search"]["functional_rank"], 2)
        for invariant in run.integrals:
            self.assertEqual(sp.expand(run.flow.derivative(invariant)), 0)

    def test_higher_dimension(self):
        data = {
            "kind": "flow",
            "variables": list("abcdef"),
            "rates": ["b", "-a", "2*d", "-2*c", "3*f", "-3*e"],
            "degree": 2,
        }
        self.assertEqual(compute(data)["search"]["functional_rank"], 3)


class GeometryTests(unittest.TestCase):
    def test_metric_rejects_invalid_inputs(self):
        for matrix in [[[1, 1], [0, 1]], [[1, 1], [1, 1]], [[1, 0], [0, 1.5]], [[1]]]:
            with self.assertRaises(ValueError):
                Metric(sp.symbols("x y"), matrix)

    def test_curved_and_flat_charts(self):
        curved = compute(load("hyperbolic"))
        self.assertFalse(curved["geometry"]["ricci_flat_identity"])
        self.assertEqual(curved["geometry"]["scalar_curvature"], "-2")
        self.assertEqual(curved["search"]["functional_rank"], 3)
        flat = compute(
            {
                "kind": "metric",
                "variables": ["r", "theta"],
                "matrix": [["1", "0"], ["0", "r^2"]],
                "vacuum": True,
                "conserve": ["r^2*vtheta"],
            }
        )
        self.assertTrue(flat["geometry"]["ricci_flat_identity"])
        self.assertEqual(flat["geometry"]["cyclic"], ["theta"])
        self.assertEqual(flat["status"], "SYMBOLIC")
        self.assertEqual(flat["nonzero"], ["r"])

    def test_generic_force_and_fiber_obstruction(self):
        coords = sp.symbols("x y z")
        velocity = sp.symbols("vx vy vz")
        k, alpha = sp.symbols("k alpha")
        phi, V, *A = (sp.Function(name)(*coords) for name in ("Phi", "V", "A1", "A2", "A3"))
        lift = StaticLift(coords, phi, V, A, k)
        projection = lift.reduce(velocity, alpha)
        F = sp.Matrix(3, 3, lambda i, j: A[j].diff(coords[i]) - A[i].diff(coords[j]))
        for i, q in enumerate(coords):
            expected = -phi.diff(q) + alpha * (-V.diff(q) + (F * sp.Matrix(velocity))[i])
            self.assertEqual(sp.expand(projection.acceleration[i] - expected), 0)
        obstr = k**2 * sum(F[i, j] ** 2 for i in range(3) for j in range(i + 1, 3)) / 2
        self.assertEqual(sp.expand(lift.metric.ricci[-1, -1] - obstr), 0)
        tangent = sp.Matrix([*velocity, 1, projection.null_speed, projection.fiber_speed])
        momenta = lift.metric.matrix * tangent
        self.assertEqual(sp.expand(tangent.dot(momenta)), 0)
        self.assertEqual(sp.expand(k * momenta[-1] - alpha * momenta[-2]), 0)

    def test_generic_electric_ricci(self):
        coords = sp.symbols("x y z")
        phi, V = (sp.Function(name)(*coords) for name in ("Phi", "V"))
        k = sp.Symbol("k")

        def laplace(f):
            return sum(f.diff(q, 2) for q in coords)

        lift = StaticLift(coords, phi, V, (0, 0, 0), k)
        expected = sp.zeros(6)
        expected[3, 5] = expected[5, 3] = k * laplace(V) / 2
        expected[3, 3] = (
            laplace(phi) - k**2 * V * laplace(V) - k**2 * sum(V.diff(q) ** 2 for q in coords) / 2
        )
        self.assertEqual((lift.metric.ricci - expected).applyfunc(sp.expand), sp.zeros(6))

    def test_gauge_change(self):
        x, y, vx, vy, k, alpha = sp.symbols("x y vx vy k alpha")
        chi = x**2 * y
        vector = (-y / 2, x / 2)
        shifted = tuple(a + chi.diff(q) for a, q in zip(vector, (x, y)))
        first, second = (
            StaticLift((x, y), x * y, y**2, A, k).reduce((vx, vy), alpha) for A in (vector, shifted)
        )
        self.assertEqual(first.acceleration, second.acceleration)
        self.assertEqual(
            sp.expand(
                second.fiber_speed - first.fiber_speed + k * (chi.diff(x) * vx + chi.diff(y) * vy)
            ),
            0,
        )

    def test_nonzero_curvature_is_reported(self):
        run = experiment(load("magnetic_obstruction"))
        self.assertEqual(run.report["status"], "FAILED_IDENTITIES")
        self.assertEqual(run.report["remaining_residuals"]["Ric(fiber,fiber)"], "B**2*k**2/2")
        with self.assertRaises(ValueError):
            run.certificate()

    def test_point_source_lift(self):
        run = experiment(load("point_lift"))
        report = run.report
        self.assertEqual(report["fit"]["parameters"], {"a2": "eta**2*k**2/4", "a3": "0", "a4": "0"})
        self.assertTrue(report["initial_residuals"])
        self.assertEqual(report["geometry"]["determinant"], "-1")
        self.assertEqual(report["geometry"]["ricci"], [])
        self.assertTrue(report["geometry"]["ricci_flat_identity"])
        self.assertEqual(report["search"]["functional_rank"], 4)
        self.assertEqual(report["search"]["basis_size"], 29)
        mu, alpha, eta, k = sp.symbols("mu alpha eta k")
        qs = run.flow.state.variables[:3]
        r = sp.sqrt(sum(q * q for q in qs))
        for q, rate in zip(qs, run.flow.rates[3:]):
            expected = q * (-(mu - alpha * eta) / r**3 + k**2 * eta**2 / (2 * r**4))
            self.assertTrue(run.flow.state.zero(rate - expected))


class ReportTests(unittest.TestCase):
    def test_public_examples_match_inputs_and_proofs(self):
        for spec in sorted(EXAMPLES.glob("*.toml")):
            with self.subTest(spec=spec.name):
                run = replay(REPORTS / f"{spec.stem}.json")
                self.assertEqual(run.report["input"], load(spec.stem))
                if run.report["status"] == "SYMBOLIC":
                    self.assertEqual(
                        run.certificate(), spec.with_suffix(".lean").read_text(encoding="utf-8")
                    )

    def test_replay_detects_changes(self):
        report = compute(scalar("0", degree=1))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.json"
            path.write_text(encode(report))
            self.assertEqual(replay(path).report, report)
            report["search"]["functional_rank"] = True
            path.write_text(encode(report))
            with self.assertRaisesRegex(ValueError, "расходится"):
                replay(path)
            path.write_text(json.dumps({"format": "other"}))
            with self.assertRaisesRegex(ValueError, "формат"):
                replay(path)

    def test_cli_status_and_replay(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            path = Path(tmp) / "test.toml"
            out = Path(tmp) / "result.json"
            for rate, expected in [("a", 0), ("1+a*x", 2), ("a^2-1", 3), ("x.__class__", 1)]:
                path.write_text(
                    f'kind="flow"\nvariables=["x"]\nparameters=["a"]\nrates=["{rate}"]\nsolve=["a"]\nconserve=["x"]'
                )
                self.assertEqual(main([str(path), "--json", str(out)]), expected)
                if expected != 1:
                    self.assertEqual(main(["--replay", str(out)]), 0)
            out.write_text("{}")
            self.assertEqual(main(["--replay", str(out)]), 1)
