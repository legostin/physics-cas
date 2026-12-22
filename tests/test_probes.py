"""Heterogeneous, interval-valued probes and links between projected channels."""

import json
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path

from physics_cas import exchange
from research.probes_checks import CASES, ROOT, controls, experiment


def measure(x, lo, hi=None):
    return [str(x), ["1"], ["1"], str(lo), str(lo if hi is None else hi)]


def scalar(rows, **options):
    return {"channels": ["x"], "probes": {"samples": rows, **options}}


def solve(data):
    return exchange.experiment(data).report["probes"]


class ProbesTests(unittest.TestCase):
    def test_reports(self):
        reports = {}
        for k in CASES:
            r = exchange.replay(ROOT / f"reports/probes/{k}.json")
            self.assertEqual(r.report["input"], experiment(k))
            self.assertEqual(r.certificate(), (ROOT / f"examples/probes/{k}.lean").read_text())
            reports[k] = r.report
        self.assertEqual(
            controls(reports), json.loads((ROOT / "reports/probes/controls.json").read_text())
        )

    def test_tampered_weights(self):
        doc = json.loads((ROOT / "reports/probes/pion.json").read_text())
        doc["probes"]["poles"]["excluded"][0]["weights"][0][1] = "0"
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "tampered.json"
            p.write_text(json.dumps(doc))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(p)

    def test_one_mixture_per_position(self):
        data = experiment("sparse")
        data["probes"]["samples"].reverse()
        r = solve(data)["poles"]
        self.assertEqual([e["cap"] for e in r["excluded"]], [0, 1, 2])
        self.assertTrue(r["unique_kernel"])
        self.assertEqual(r["masses_squared"], ["0", "1", "4"])
        self.assertEqual(r["action"]["bias"], ["2/5"])
        for endpoint in ("low", "high"):
            self.assertEqual(r["forecasts"][0][endpoint]["value"], "244/585")

    def test_contact_and_noninteger_mass(self):
        rows = [measure(i, 1 + 2 * i - F(6, 3 * i + 5)) for i in range(1, 6)]
        r = solve(scalar(rows, degree=1, queries=[["8", ["2"], ["-1"]]]))["poles"]
        self.assertEqual(r["cap"], 1)
        self.assertTrue(r["unique_kernel"])
        self.assertEqual(r["action"]["contact"], [[["1"]], [["2"]]])
        self.assertEqual(r["action"]["fields"][0]["mass_squared"], "5/3")
        self.assertEqual(F(r["forecasts"][0]["low"]["value"]), -2 * (17 - F(6, 29)))

    def test_shared_offset_excludes_flat_response(self):
        data = scalar(
            [measure(1, 0) + [["1"]], measure(2, 1) + [["1"]]], max_poles=0, systematics=["shared"]
        )
        self.assertEqual(solve(data)["poles"]["status"], "EXCLUDED")
        data["probes"]["samples"][0][-1] = ["0"]
        self.assertEqual(solve(data)["poles"]["action"]["bias"], ["1"])

    def test_repeated_root_is_not_a_field(self):
        rows = [measure(x, F(1, (x + 1) ** 2)) for x in range(1, 6)]
        p = solve(scalar(rows))["poles"]
        self.assertEqual(p["cap"], 2)
        self.assertEqual(p["status"], "RELAXED")
        self.assertIsNone(p["action"])
        self.assertFalse(p["unique_kernel"])

    def test_order_limit_and_mass_floor(self):
        data = scalar([measure(1, "1/2"), measure(2, "1/3")], max_poles=1, floor="2")
        self.assertEqual(solve(data)["poles"]["status"], "EXCLUDED")
        data["probes"]["floor"] = "1"
        self.assertEqual(solve(data)["poles"]["masses_squared"], ["1"])

    def test_interval_reconstruction(self):
        r = solve(
            scalar(
                [measure(1, "0.49", "0.51"), measure(2, "0.33", "0.34")],
                queries=[["4", ["1"], ["1"]]],
            )
        )["poles"]
        self.assertFalse(r["unique_kernel"])
        self.assertEqual(r["status"], "MINIMAL_POLES")
        lo, hi = map(F, r["mass_intervals"][0])
        self.assertLess(lo, 1)
        self.assertGreater(hi, 1)
        test = r["forecasts"][0]
        self.assertLess(F(test["low"]["value"]), F(1, 5))
        self.assertGreater(F(test["high"]["value"]), F(1, 5))

    def test_invisible_response(self):
        r = solve(experiment("blind"))["poles"]
        self.assertEqual(r["forecasts"][0], {"status": "BLIND", "direction": ["0", "1", "0"]})
        self.assertFalse(r["unique_kernel"])

    def test_no_rational_witness_does_not_mean_no_solution(self):
        rows = [measure(x, F(2 * x + 4, x * x + 4 * x + 2)) for x in range(1, 5)]
        result = solve(scalar(rows))["poles"]
        self.assertEqual(result["status"], "RELAXED")
        self.assertEqual(result["cap"], 2)

    def test_decays_and_jumps(self):
        data = scalar(
            [measure(1, "3/4"), measure(2, "1/2"), measure(3, "1/4")],
            queries=[["3", ["1"], ["1"]]],
            curve_error="1/1000",
        )
        result = solve(data)["curve"]["tests"][0]["average"]
        for side in ("low", "high"):
            self.assertEqual(result[side]["attained"], "5/8")
        data["probes"]["samples"][1] = measure(2, "7/8")
        self.assertEqual(solve(data)["curve"]["status"], "EXCLUDED")

    def test_common_bias_in_curve(self):
        data = scalar(
            [measure(1, "3/4") + [["1"]], measure(2, "1/2") + [["1"]]],
            queries=[["2", ["1"], ["1"]]],
            curve_error="1/1000",
            systematics=["cal"],
        )
        t = solve(data)["curve"]["tests"][0]
        self.assertEqual(t["direct"]["high"]["outer"], "1/2")
        self.assertEqual(t["average"]["high"]["outer"], "3/4")

    def test_holdout_cannot_change_the_law(self):
        data = experiment("pion")
        out = solve(data)["link"]
        self.assertEqual(out["constant"]["status"], "EXCLUDED")
        self.assertEqual(out["second"]["coefficient"], ["3/2", "1"])
        self.assertTrue(out["second"]["holdout"][0]["matches"])
        data["probes"]["samples"][-1][3:] = ["1/1000", "2/1000"]
        data["probes"]["max_poles"] = 0
        data["probes"].pop("curve_error")
        other = solve(data)["link"]
        self.assertFalse(other["second"]["holdout"][0]["matches"])
        for t in (out, other):
            t["second"]["holdout"][0].pop("matches")
        self.assertEqual(out["second"], other["second"])
        self.assertEqual(out["constant"], other["constant"])

    def test_independent_slope_can_reject_heldout_success(self):
        result = solve(experiment("pion"))
        self.assertEqual(result["curve"]["separation"]["index"], 4)
        link = result["link"]
        self.assertTrue(link["second"]["holdout"][0]["matches"])
        s = link["slope"]
        self.assertFalse(s["matches"])
        self.assertTrue(s["excluded"])
        self.assertLess(F(s["chord"]["upper"]), F(431, 1000))
        self.assertNotEqual(link["second"]["coefficient"], s["refit"]["coefficient"])

    def test_inconclusive_is_not_excluded(self):
        data = scalar(
            [measure(1, 0, 1)], link={"components": [["1", "0", "1", "0"]] * 2, "holdout": []}
        )
        t = solve(data)["link"]
        self.assertEqual(t["constant"]["status"], "UNRESOLVED")
        self.assertEqual(t["second"]["status"], "CENTRAL_WITNESS")

    def test_bad_input(self):
        for option in (
            {"max_poles": True},
            {"degree": 2},
            {"systematics": ["x"]},
            {"floor": "-1"},
            {"samples": [measure(0, 1)]},
            {"samples": [measure(1, 1, 0)]},
            {"samples": [measure("bad", 0)]},
            {"samples": [measure(1, "1/0")]},
            {"curve_error": "1/10"},
            {"queries": [["0", ["1"], ["1"]]]},
            {"link": {"components": []}},
            {"samples": [["1", ["1"], ["1", "0"], "1", "2"]]},
        ):
            data = scalar([measure(1, 1)])
            data["probes"].update(option)
            with self.subTest(option=option), self.assertRaises(ValueError):
                solve(data)
        data = experiment("pion")
        data["probes"]["link"]["holdout"] = ["999"]
        with self.assertRaises(ValueError):
            solve(data)
