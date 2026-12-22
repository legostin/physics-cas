"""The calibration must be frozen before the differential test."""

import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

import sympy as sp
from mpmath import mp

from physics_cas import exchange, line_filter
from physics_cas.lab import encode
from physics_cas.validated import Unresolved
from research.chen_data import extract
from research.transfer_checks import EXAMPLES, ROOT, controls, experiment

Q = sp.Rational
REPORTS = ROOT / "reports/transfer"


def fixed():
    data = experiment()
    source = data.pop("mixtures")
    data["transfer"]["fit"] = {
        "samples": source["samples"],
        "modes": [["1/500", "6.7026600765709"], ["1/30", "35.381788885607"]],
        "offset": "-2.1984803315435",
        "vector": "11.8744157234522",
    }
    return data


def run(data):
    return exchange.experiment(data).report["transfer"]


class FilterTests(unittest.TestCase):
    def test_nuisance_and_drift(self):
        # Arbitrary signed nuisance amplitude, a coherent quadratic drift
        # and a target of amplitude -7. Round observations outwards.
        with mp.workdps(75):
            rows = []
            for j in range(11):
                y = mp.exp(-mp.mpf(j) / 2) * 10**9 - 7 * mp.exp(-j) + 13 * j * j - 23 * j - 91
                rows.append((Q(j), Q(mp.nstr(y, 46)), Q(1, 10**28)))
        audit, bound = line_filter.search(rows, Q(1), [Q(1, 2), Q(1, 2)], 2)
        self.assertEqual(audit["status"], "BOUNDED")
        self.assertGreaterEqual(bound.rational()[1], 7)
        self.assertLess(bound.rational()[1], 7 + Q(1, 10**17))

    def test_uninformative(self):
        rows = [(Q(x), Q(0), Q(1)) for x in (1, 2, 4, 8)]
        for nuisance, status in (([Q(1)], "COINCIDENT"), ([Q(2)], "NO_GRID")):
            info, bound = line_filter.search(rows, Q(1), nuisance)
            self.assertEqual(info["status"], status)
            self.assertIsNone(bound)

    def test_close_rates(self):
        rows = [(Q(x), Q(0), Q(1)) for x in range(4)]
        audit, bound = line_filter.search(rows, Q(1), [1 + Q(1, 10**55)])
        self.assertEqual(audit["status"], "UNRESOLVED")
        self.assertIsNone(bound)

    def test_irregular_subsets(self):
        rows = [(Q(x), Q(100), Q(1)) for x in (0, 2, 5, 8, 11)]
        result, _ = line_filter.search(rows, Q(1), [Q(2)])
        self.assertEqual(result["trials"][0]["positions"], ["2", "5", "8"])


class TransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.run_case = exchange.experiment(experiment())
        cls.out = cls.run_case.report["transfer"]

    def test_reproduce_and_crosscheck(self):
        report = self.run_case.report
        self.assertEqual(encode(report), (REPORTS / "chen.json").read_text())
        self.assertEqual(self.run_case.certificate(), (EXAMPLES / "chen.lean").read_text())
        with mp.workdps(100):
            independent = controls(report)
        self.assertEqual(encode(independent), (REPORTS / "controls.json").read_text())
        self.assertLess(Fraction(independent["backgrounds"][1]["gain_ceiling"]), Fraction(2, 5))
        self.assertGreater(Fraction(independent["backgrounds"][2]["gain_ceiling"]), Fraction(2, 5))

    def test_transfer_bound(self):
        filt = self.out["filter"]
        self.assertEqual(len(self.out["calibration"]), 17)
        self.assertEqual(len(self.out["predictions"]), 9)
        self.assertEqual(filt["trials"][filt["choice"]]["positions"], ["200", "400", "600", "800"])
        self.assertTrue(filt["incompatible"])
        self.assertEqual(filt["lean"]["status"], "INCOMPATIBLE")
        self.assertLess(Q(filt["gain_ceiling"][1]), Q(filt["lean"]["strict_gain_ceiling"]))
        self.assertLess(Q(filt["vector_ceiling_mPa"][1]), Q("0.872"))
        self.assertGreater(Q(self.out["predictions"][0]["fN"][0]), 4411)

    def test_fixed_input_and_reversed_sectors(self):
        data = fixed()
        same = run(data)
        self.assertEqual(same["poles"], self.out["poles"])
        self.assertEqual(same["filter"]["lean"]["status"], "LOCAL")
        test = data["transfer"]["test"]
        test["plate"], test["reference"] = test["reference"], test["plate"]
        other = run(data)
        self.assertEqual(other["calibration"], same["calibration"])
        self.assertEqual(other["filter"], same["filter"])
        for a, b in zip(same["predictions"], other["predictions"], strict=True):
            self.assertEqual(list(map(Q, a["fN"])), [-Q(x) for x in reversed(b["fN"])])

    def test_change_holdout_keeps_fit(self):
        data = fixed()
        test = data["transfer"]["test"]
        test["samples"][1][1] = "-500"
        test["padding_fN"] = "120"
        trial = run(data)
        self.assertEqual(trial["poles"], self.out["poles"])
        self.assertEqual(trial["calibration"], self.out["calibration"])
        self.assertFalse(trial["filter"]["incompatible"])

    def test_scalar_composition_cannot_evade_filter(self):
        data = fixed()
        data["spectra"]["mass"] = "1 + n*(chi^2-1)/2 + n*s"
        alt = run(data)
        self.assertNotEqual(alt["predictions"], self.out["predictions"])
        self.assertEqual(alt["poles"][-1], self.out["poles"][-1])
        self.assertEqual(
            alt["filter"]["gain_times_vector_mPa"], self.out["filter"]["gain_times_vector_mPa"]
        )

    def test_identical_plates(self):
        data = fixed()
        test = data["transfer"]["test"]
        test["reference"] = test["plate"]
        trial = run(data)
        self.assertNotIn("fixed", trial)
        self.assertNotIn("gain_ceiling", trial["filter"])
        for p in trial["predictions"]:
            self.assertLessEqual(Q(p["fN"][0]), 0)
            self.assertGreaterEqual(Q(p["fN"][1]), 0)

    def test_failed_calibration(self):
        for change in ({"offset": "0"}, {"modes": [["1/100", "5"]]}, {"vector": "-2"}):
            data = fixed()
            data["transfer"]["fit"].update(change)
            with self.assertRaises(ValueError):
                run(data)

    def test_no_misleading_certificate_without_filter(self):
        data = fixed()
        data["transfer"]["test"]["samples"] = data["transfer"]["test"]["samples"][:3]
        case = exchange.experiment(data)
        self.assertEqual(case.report["transfer"]["filter"]["status"], "NO_GRID")
        with self.assertRaisesRegex(ValueError, "сертификата"):
            case.certificate()

    def test_invalid_geometry_or_noise(self):
        for change in (
            {"radius_nm": "400"},
            {"spread": "-1"},
            {"drift_degree": True},
            {"plate": [["100", "1", "Unknown"]]},
            {"min_abs_gain": "-1"},
        ):
            data = fixed()
            data["transfer"]["test"].update(change)
            with self.assertRaises(ValueError):
                run(data)

    def test_reject_degenerate_projection(self):
        data = fixed()
        data["composition"] = {k: {"p": "1", "n": "0"} for k in data["composition"]}
        with self.assertRaises(Unresolved):
            run(data)

    def test_corrupted_report(self):
        report = json.loads((REPORTS / "chen.json").read_text())
        report["transfer"]["filter"]["incompatible"] = False
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "case.json"
            p.write_text(encode(report))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(p)

    def test_require_pinned_figure(self):
        with self.assertRaises(ValueError):
            extract(b"PDF")
