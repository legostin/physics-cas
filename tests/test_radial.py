"""Exact Taylor propagation, inverse ambiguity and inference without access to the action."""

import contextlib
import io
import json
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

import sympy as sp

from physics_cas import radial
from physics_cas.profiles import (
    Profiles,
    flow,
    infer_rate,
    infer_rational,
    read_profiles,
)
from physics_cas.spherical import Shell, integrate, residuals
from physics_cas.taylor import Jet, solve
from physics_cas.tomography import Measurement, gauge_branches, reconstruct

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/radial"
REPORTS = ROOT / "reports/radial"


def metric(name):
    return json.loads((EXAMPLES / f"{name}.json").read_text())


def sample(q=1, p=1, order=9, gauge="1+phi^4", energy="phi/7", slope=1, radius=2):
    sh = Shell(4, radius, q, p)
    law = read_profiles(4, {"action": {"gauge": gauge, "energy": energy}}, order)
    sol = integrate(sh, sp.Rational(2, 3), slope, law, order)
    return Measurement(sh, sol.norm, sol.lapse)


class TaylorTests(unittest.TestCase):
    def test_regular_and_zero_constant_powers(self):
        t = Jet.coordinate(0, 8)
        self.assertEqual(((1 + t) ** -3 * (1 + t) ** 3), 1 + t * 0)
        self.assertEqual((t**3 * (1 + t)) ** 2, t**6 * (1 + 2 * t + t**2))
        self.assertEqual(((3 + t) ** 2).sqrt(), 3 + t)
        self.assertEqual((1 / (1 - t)).c, (1,) * 9)
        self.assertEqual((t**0).first, 0)
        with self.assertRaises(ValueError):
            _ = t**-1

    def test_precision_never_invented(self):
        t = Jet.coordinate(0, 7)
        self.assertEqual((t.cut(3) + t).order, 3)
        self.assertEqual((t * t.cut(2)).order, 2)
        self.assertEqual(t.at(t.cut(5)).order, 5)
        self.assertEqual(t.derivative().integral(), t)
        with self.assertRaises(ValueError):
            t.cut(8)
        with self.assertRaises(ValueError):
            t.at(t + 1)
        with self.assertRaises(ValueError):
            Jet((1.0,))

    def test_reversion_both_directions(self):
        t = Jet.coordinate(0, 10)
        f = -3 * t / (2 + t) + 5 * t**4
        self.assertEqual(f.reverse().at(f), t)
        self.assertEqual(f.at(f.reverse()), t)
        with self.assertRaises(ValueError):
            (t**2).reverse()

    def test_nonautonomous_analytic_system(self):
        y, z = solve(lambda t, y, z: (z, t - y), [0, 0], 10)
        self.assertEqual(y.c[3], sp.Rational(1, 6))
        self.assertEqual(y.c[5], -sp.Rational(1, 120))
        self.assertEqual(y.derivative(), z.cut(9))
        with self.assertRaises(ValueError):
            solve(lambda t, y: (t.cut(0),), [1], 2)

    def test_flow_nonrational_couplings(self):
        laws = flow(
            {
                "initial": {"a": "0", "b": "1"},
                "derivative": {"a": "b", "b": "-a"},
                "gauge": "b^2+a^2",
                "energy": "s+a/b",
            },
            10,
        )
        self.assertEqual(laws.gauge, Jet.constant(1, 10))
        self.assertEqual(laws.energy.c[1:6], (2, 0, sp.Rational(1, 3), 0, sp.Rational(2, 15)))

    def test_invalid_flow(self):
        spec = {"initial": {"g": "1"}, "derivative": {"g": "g"}, "gauge": "g", "energy": "0"}
        for update in (
            {"gauge": "(g-1)/(g-1)"},
            {"energy": "s/s"},
            {"derivative": {"g": "0/(g-1)"}},
            {"derivative": {}},
            {"gauge": "__import__('os')"},
            {"gauge": "-g"},
            {"initial": {"s": "1"}, "derivative": {"s": "s"}},
        ):
            with self.subTest(update=update), self.assertRaises(ValueError):
                flow(spec | update, 8)

    def test_rational_fit_has_holdout(self):
        t = Jet.coordinate(0, 10)
        x = sp.Symbol("x")
        v = (1 + t**4) ** -1
        self.assertEqual(sp.cancel(infer_rational(v, x) - 1 / (1 + x**4)), 0)
        self.assertIsNone(infer_rational(v + t**10, x))

    def test_log_derivative_and_false_continuation(self):
        g = read_profiles(5, {"action": {"curvature": "1-3*phi^2"}}, 10).gauge
        (law,) = infer_rate(g)
        self.assertEqual((law["power"], law["coefficients"]), (3, ["4", "-4", "45", "-48"]))
        self.assertEqual(flow(law["gauge_flow"], 10).gauge, g)
        self.assertFalse(infer_rate(g + Jet.coordinate(0, 10) ** 10))


class SphericalTests(unittest.TestCase):
    def test_exact_electrovacuum(self):
        t = Jet.coordinate(0, 10)
        r = 2 + t
        for d, q, p, expected in (
            (4, 1, 1, (1 - 1 / r) ** 2 - r**2 / 100),
            (5, 1, 0, 1 - 7 / (6 * r**2) + 1 / (6 * r**4)),
        ):
            shell = Shell(d, 2, q, p)
            profiles = Profiles(
                Jet.constant(1, 10), Jet.constant(sp.Rational(3, 100) if d == 4 else 0, 10)
            )
            b = integrate(shell, expected.c[0], 0, profiles, 10)
            self.assertEqual(b.norm, expected)
            self.assertEqual(b.electric, q / r ** (d - 2))
            self.assertIsNone(b.lapse.first)
            self.assertIsNone(b.scalar.first)
            with self.assertRaisesRegex(ValueError, "координаты"):
                reconstruct([Measurement(shell, b.norm, b.lapse)])

    def test_horizon_bad_charge_and_slope(self):
        law = Profiles(Jet.constant(1, 5), Jet.constant(0, 5))
        with self.assertRaises(ValueError):
            integrate(Shell(4, 2, 1, 1), 0, 1, law, 5)
        for args in ((5, 2, 1, 1), (3, 2, 1, 0), (4, 0, 1, 0)):
            with self.assertRaises(ValueError):
                Shell(*args)
        a = sample()
        with self.assertRaises(ValueError):
            reconstruct([replace(a, lapse=-a.lapse)])

    def test_unsolved_angular_equation_detects_tampering(self):
        sh = Shell(4, 2, 1, 0)
        laws = Profiles(Jet.constant(1, 6), Jet.constant(0, 6))
        b = integrate(sh, 1, 1, laws, 6)
        # Perturb both metric functions and check the curvature residuals explicitly.
        t = Jet.coordinate(0, 6)
        with self.assertRaisesRegex(ArithmeticError, "tt"):
            residuals(sh, replace(b, norm=b.norm + t**6), laws)
        with self.assertRaisesRegex(ArithmeticError, "rr"):
            residuals(sh, replace(b, lapse=b.lapse + t**6), laws)
        self.assertEqual(residuals(sh, b, laws)["angular"], 4)

    def test_baseline_clock_and_field_delays(self):
        run = radial.experiment(radial.load(EXAMPLES / "five.toml"))
        base, tuned, _ = run["scenes"]["electric"]["pairs"]
        self.assertEqual(base["gaps"]["electric"], {"order": 4, "difference": "15/8"})
        self.assertEqual(base["gaps"]["norm"], {"order": 5, "difference": "-1/16"})
        self.assertEqual(base["gaps"]["clock"]["order"], 6)
        self.assertEqual(tuned["gaps"]["norm"]["order"], 7)
        self.assertEqual(tuned["gaps"]["clock"]["order"], 8)

    def test_zero_and_single_flux(self):
        for q, p in ((1, 0), (0, 1), (0, 0)):
            obs = sample(q, p, 8)
            ans = reconstruct([obs])
            branch = ans.branches[0]
            if not (q or p):
                self.assertEqual(ans.status, "UNCONSTRAINED")
                self.assertIsNone(branch.gauge)
                self.assertEqual(branch.energy.order, 7)
            else:
                self.assertEqual(ans.status, "UNIQUE")
                self.assertEqual(branch.gauge.c, (1, 0, 0, 0, 1, 0, 0))
                self.assertEqual(branch.energy.order, 6)

    def test_constant_shift_of_lapse_and_orientation(self):
        a = sample(1, 0, 8, "2+phi", slope=-2)
        b = reconstruct([replace(a, lapse=a.lapse + 13)]).branches[0]
        self.assertEqual(b.gauge.c[:2], (2, -1))
        self.assertEqual(b.energy.c[1], -sp.Rational(1, 7))

    def test_unbalanced_dyon(self):
        obs = sample(2, 1, 8, "3+phi")
        a, b = reconstruct([obs]).branches
        self.assertEqual(a.gauge * b.gauge, Jet.constant(4, 6))
        self.assertEqual({a.gauge.c[0], b.gauge.c[0]}, {3, sp.Rational(4, 3)})

    def test_balanced_quadratic_constraint(self):
        a = sample()
        one = reconstruct([a])
        self.assertEqual(one.status, "COINCIDENT")
        self.assertEqual(one.branches[0].gauge.order, 3)
        self.assertEqual(one.branches[0].free_tail, (sp.Rational(1, 32), 0, -sp.Rational(1, 32)))
        b = sample(2, 2)
        two = reconstruct([a, b])
        self.assertEqual(two.status, "RECIPROCAL")
        self.assertEqual({br.gauge.c[4] for br in two.branches}, {-1, 1})
        self.assertTrue(all(br.energy.c[8] == 0 for br in two.branches))
        # Changing just the initial radius also gives two weights.
        self.assertEqual(reconstruct([a, sample(radius=3)]).branches, two.branches)

    def test_second_ratio_and_extra_coefficient(self):
        a, b = sample(), sample(1, 2, slope=2, radius=3)
        fit = reconstruct([a, b])
        self.assertEqual(fit.status, "UNIQUE")
        self.assertEqual(fit.branches[0].gauge.c, (1, 0, 0, 0, 1, 0, 0, 0, 0))
        self.assertEqual(fit.branches[0].energy.order, 8)
        self.assertEqual(reconstruct([b, a]), fit)
        self.assertIsNone(fit.branches[0].free_tail)

    def test_genuinely_different_metric_continuations(self):
        # For one pure electric shell U8 and G8 only occur in one combination.
        a = sample(1, 0)
        b = sample(1, 0, gauge="1+phi^4+32*phi^8", energy="phi/7+phi^8")
        self.assertEqual(a, b)
        self.assertNotEqual(sample(1, 0, 10), sample(1, 0, 10, "1+phi^4+32*phi^8", "phi/7+phi^8"))

    def test_incompatible_shells_and_short_series(self):
        obs = sample(1, 0)
        for b in (
            sample(1, 0, energy="phi"),
            sample(1, 0, gauge="1+phi^3"),
            sample(1, 0, energy="phi/7+phi^8"),
        ):
            self.assertEqual(reconstruct([obs, b]).status, "INCOMPATIBLE")
        with self.assertRaises(ValueError):
            reconstruct([obs, sample(order=8)])
        with self.assertRaises(ValueError):
            reconstruct([])

    def test_nonanalytic_discriminant(self):
        shell = Shell(4, 1, 1, 1)
        for w in (Jet((2, 1, 1)), Jet((2, 0, -1)), Jet((1, 0, 0))):
            with self.assertRaises(ValueError):
                gauge_branches(shell, w)
        with self.assertRaises(ValueError):
            gauge_branches(Shell(4, 1, 0, 0), Jet((1, 0, 0)))


class PlatformTests(unittest.TestCase):
    def test_geometry_only_export(self):
        data = radial.load(EXAMPLES / "five.toml")
        report = radial.experiment(data)
        clean = radial.metric_only(report, "left")
        self.assertEqual(clean, metric("geometry"))
        self.assertEqual(set(clean), {"dimension", "measurements"})
        row = clean["measurements"]["electric"]
        self.assertEqual(set(row), {"radius", "norm", "lapse", "electric", "magnetic"})
        row["slope"] = "1"
        with self.assertRaises(ValueError):
            radial.experiment(clean)

    def test_guessing_from_external_metric_only(self):
        output = radial.experiment(metric("exterior"))
        laws = radial.library(output)
        self.assertEqual(laws, metric("dilaton"))
        (spec,) = laws["models"].values()
        self.assertEqual(spec["flow"]["derivative"], {"g": "(-1)*g"})
        self.assertEqual(output["observations"]["exterior"]["slope"], "7/20")

    def test_pair_generated_without_theory_or_field(self):
        data = metric("dyons")
        data["measurements"] = {"only": data["measurements"]["balanced"]}
        output = radial.experiment(data)
        self.assertEqual(output["status"], "RECIPROCAL")
        library = radial.library(output)
        self.assertEqual(library, metric("branches"))
        a, b = [read_profiles(4, v, 18) for v in library["models"].values()]
        self.assertEqual(a.gauge * b.gauge, Jet.constant(1, 18))

    def test_incompatible_observations(self):
        data = metric("dyons")
        measurements = data["measurements"]
        row = measurements["magnetic"]
        row["norm"][-1] = str(sp.Rational(row["norm"][-1]) + 1)
        # The change in N_16 modifies the inferred potential already at order 14.
        self.assertEqual(radial.experiment(data)["status"], "INCOMPATIBLE")

    def test_reject_bad_data(self):
        for x in ("1/0", "0.123", "(1+2)", "a()", "0/-1", "2/3/4", 0.1):
            with self.subTest(x=x), self.assertRaises(ValueError):
                radial.coefficient(x)
        for order in (-1, 2, 10.0, True, 21):
            with self.assertRaises(ValueError):
                radial.experiment(metric("geometry") | {"order": order})
        with self.assertRaises(ValueError):
            radial.experiment({"order": 4, "dimension": 4, "scenes": {}})
        with self.assertRaises(ValueError):
            radial.experiment({"dimension": 4, "measurements": {}, "slope": "1"})

    def test_strict_replay_and_tampering(self):
        report = radial.replay(REPORTS / "recovered.json")
        self.assertEqual(radial.library(report), metric("rate"))
        with tempfile.TemporaryDirectory() as td:
            file = Path(td) / "tampered.json"
            report["branches"][0]["gauge"][4] = "0"
            file.write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, "расходится"):
                radial.replay(file)

    def test_library_forecast(self):
        forecast = radial.replay(REPORTS / "forecast.json")
        run = forecast["scenes"]["new"]
        self.assertEqual(run["predictions"]["left"], run["predictions"]["branch1_log_rate_1"])
        self.assertNotEqual(run["predictions"]["right"], run["predictions"]["branch1_log_rate_1"])
        self.assertEqual(forecast["order"], 16)
        self.assertNotEqual(forecast["input"]["scenes"]["new"]["electric"], "1")

    def test_public_pipeline(self):
        with tempfile.TemporaryDirectory() as td, contextlib.redirect_stdout(io.StringIO()):
            lib = Path(td) / "guesses.json"
            report = Path(td) / "fit.json"
            code = radial.main(
                [
                    "--infer",
                    str(EXAMPLES / "exterior.json"),
                    "--library",
                    str(lib),
                    "--json",
                    str(report),
                ]
            )
            self.assertEqual(code, 0)
            self.assertEqual(radial.main(["--replay", str(report)]), 0)
            self.assertEqual(json.loads(lib.read_text()), metric("dilaton"))
            f = Path(td) / "new.toml"
            f.write_text(
                (EXAMPLES / "exterior_test.toml")
                .read_text()
                .replace("dilaton.json", "guesses.json")
            )
            self.assertEqual(radial.main([str(f)]), 0)
            f.write_text(f.read_text().replace("dimension = 4", "dimension = 5"))
            with self.assertRaises(ValueError):
                radial.load(f)

    def test_short_run_and_invalid_requests(self):
        source = str(EXAMPLES / "dyons.json")
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(
                radial.main(["--infer", source, "--only", "balanced", "--order", "9"]), 0
            )
            self.assertEqual(radial.main(["--infer", source, "--only", "absent"]), 1)
            self.assertEqual(radial.main(["--infer", source, "--order", "20"]), 1)
            with self.assertRaises(SystemExit):
                radial.main(["--infer", source, "--json", source])

    def test_held_out_selection_without_refit(self):
        data = metric("dyons")
        laws = metric("branches")
        data["measurements"] = {"second": data["measurements"]["magnetic"]}
        for order, count in ((4, 2), (5, 1)):
            report = radial.experiment({"sample": data | {"order": order}, "library": laws})
            self.assertEqual(len(report["survivors"]), count)
        self.assertEqual(report["survivors"], ["branch1_rational_1"])
        self.assertEqual(
            report["models"]["branch2_rational_1"]["gaps"]["second"]["norm"],
            {"order": 5, "difference": "12/125"},
        )
        del laws["models"]["branch1_rational_1"]
        self.assertEqual(radial.experiment({"sample": data, "library": laws})["status"], "REJECTED")

    def test_flux_scale_alone_does_not_select_branch(self):
        data = metric("dyons")
        del data["measurements"]["magnetic"]
        report = radial.experiment({"sample": data, "library": metric("branches")})
        self.assertEqual(len(report["survivors"]), 2)
        with self.assertRaises(ValueError):
            radial.experiment({"sample": data, "library": metric("rate")})


if __name__ == "__main__":
    unittest.main()
