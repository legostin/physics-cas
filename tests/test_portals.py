"""Search, certificates and deliberately false shared-action fits."""

import json
import tempfile
import unittest
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from unittest.mock import patch

from physics_cas import exchange, portal_audit, portal_search, portals
from physics_cas.lab import encode
from research.portals_checks import CASES, EXAMPLES, ROOT, controls, experiment

REPORTS = ROOT / "reports/portals"


def degenerate(n, contradiction=False):
    # t = sum(x_i^2), W <= t. Optionally x² = y² and xy = 0.
    def exact(v):
        return tuple((F(x), F(x)) for x in v)

    forms = {}
    for i, j in combinations_with_replacement(range(n), 2):
        d = int(i == j)
        a = (1 if i == 0 else -1) * d * int(contradiction)
        c = int(i != j and contradiction)
        forms[i, j] = exact([d, -d, 0, a, -a, c, -c])
    return portal_search.Problem(
        n, forms, exact([0, 0, 1, 0, 0, 0, 0]), {"inverse": (-1, 1, -1, 0, 0, 0, 0)}, list(range(7))
    )


class ProjectiveTests(unittest.TestCase):
    def test_mixture_is_not_a_single_action(self):
        p = degenerate(2, True)
        coarse = portal_search.solve(p, F(1, 100), 0)
        self.assertEqual(coarse["outer"], ["0", "1"])
        self.assertEqual(coarse["status"], "UNRESOLVED")
        fine = portal_search.solve(p, F(1, 100), 4)
        self.assertEqual(fine["status"], "EXCLUDED")
        self.assertEqual(fine["splits"], 2)
        portal_audit.branch(p, fine, F(1, 100), 0)

    def test_multiple_dimensions_and_zero_vector(self):
        for n in (1, 2, 3, 4):
            p = degenerate(n)
            result = portal_search.solve(p, F(1, 100), 0)
            self.assertEqual(len(result["leaves"]), 2 ** (n - 1))
            self.assertEqual(result["inner"], [["0", "1"]])
            portal_audit.branch(p, result, F(1, 100), 0)

    def test_zero_inverse_cannot_certify_a_model(self):
        p = degenerate(1)
        p.nuisance["inverse"] = (0, 0, 1, 0, 0, 0, 0)
        p.scalar[0, 0] = tuple((F(x), F(x)) for x in (0, 0, 0, 0, 0, 0, 0))
        self.assertEqual(portal_search.solve(p, F(1, 10), 0)["status"], "UNRESOLVED")

    def test_interval_sign_and_half_weight(self):
        m = {(0, 0): ((F(1), F(2)),), (0, 1): ((F(-3), F(4)),), (1, 1): ((F(2), F(3)),)}
        v = (F(1), F(-2))
        self.assertEqual(portal_search.combine(m, v, v), ((F(-7), F(26)),))
        self.assertEqual(portal_search.combine(m, v, (F(0), F(1))), ((F(-9), F(0)),))

    def test_unbounded_relaxation_does_not_exclude(self):
        p = degenerate(1)
        p.vector = ((F(0), F(0)),) * len(p.labels)
        ans = portal_search.solve(p, F(1, 100), 1)
        self.assertEqual(ans["status"], "UNRESOLVED")
        self.assertNotIn("outer", ans)

    def test_partial_integer_budget(self):
        p = degenerate(2)
        r = portal_search.solve(p, F(1, 100), 0, 1)
        self.assertEqual(r["integer"]["coefficients"], [0, -1, 0])
        portal_audit.branch(p, r, F(1, 100), 1)

    def test_refuse_nonhomogeneous_and_unstable_templates(self):
        for change in (
            {"mass": "1 + (1+a)*p*(chi^2-1) + b*n*s"},
            {"mass": "1 + (a+b)*p*(chi^2-1)"},
            {"potential": "-s^2"},
            {"potential": "a*s^2"},
            {"potential": "s^2"},
        ):
            data = experiment("chen")
            data["spectra"].update(change)
            with self.assertRaises(ValueError):
                portals.compile_model(data)

    def test_input_bounds(self):
        for change in (
            {"max_drift": "-1"},
            {"drift_degree": 5},
            {"sign": 2},
            {"min_abs_gain": "0"},
            {"max_abs_gain": "1/10"},
        ):
            data = experiment("chen")
            data["portals"]["experiments"][1].update(change)
            with self.assertRaises(ValueError):
                portals.compile_model(data)


class PortalBenchmarks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reports = {k: json.loads((REPORTS / f"{k}.json").read_text()) for k in CASES}
        cls.main = cls.reports["chen"]["portals"]["branches"]["1,1"]

    def test_inverse_from_synthetic_readings(self):
        run = exchange.experiment(experiment("blind"))
        self.assertEqual(run.report, self.reports["blind"])
        self.assertEqual(run.certificate(), (EXAMPLES / "blind.lean").read_text())
        branches = run.report["portals"]["branches"]
        self.assertEqual(branches["1,1"]["status"], "EXCLUDED")
        b = branches["1,-1"]
        self.assertEqual(b["integer"]["coefficients"], [2, -3, 1])
        lo, hi = map(F, b["outer"])
        self.assertLess(lo, F(1, 13))
        self.assertGreater(hi, F(1, 13))
        self.assertLess(abs(F(b["prediction"]["curves"][1]["gain"]) + F(7, 10)), F(1, 10**6))

    def test_continuous_interval_and_minimum(self):
        r = self.main
        self.assertEqual(len(r["inner"]), 1)
        self.assertEqual(len(r["bridges"]), 9)
        self.assertEqual(r["integer"]["height"], 100)
        self.assertEqual(r["integer"]["coefficients"], [43, -57, 6])
        self.assertEqual(r["integer"]["checked"][0]["pair"], [37, -49])
        low, high = map(F, r["outer"])
        a, b = map(F, r["inner"][0])
        self.assertLess(low, a)
        self.assertLess(b, high)
        self.assertLess(max(a - low, high - b), F(3, 10**6))
        self.assertGreater(F(r["prediction"]["scalar_drop"][0]), 40)

    def test_independent_substitution(self):
        self.assertEqual(encode(controls(self.reports)), (REPORTS / "controls.json").read_text())

    def test_check_without_rerunning_optimization(self):
        with patch("physics_cas.portal_search.maximize", side_effect=AssertionError):
            for name in CASES:
                path = REPORTS / f"{name}.json"
                self.assertEqual(portal_audit.audit(path), self.reports[name])

    def test_corrupt_certificates(self):
        def corrupt(entry, what):
            if what == "price":
                next(t for t in entry["leaves"].values() if "dual" in t)["dual"] = {}
            elif what == "tree":
                entry["leaves"].popitem()
            elif what == "bridge":
                next(iter(entry["bridges"].values()))["inverse"] = "0"
            elif what == "rank":
                entry["slices"][0]["lower"]["witness"]["0,0"] = "0"
            elif what == "height":
                entry["integer"]["checked"] = []
            elif what == "forecast":
                entry["prediction"]["curves"][1]["gain"] = "1"
            elif what == "range":
                entry["inner"][0][0] = "0"

        with tempfile.TemporaryDirectory() as root:
            for damage in ("price", "tree", "bridge", "rank", "height", "forecast", "range"):
                with self.subTest(damage=damage):
                    record = deepcopy(self.reports["chen"])
                    corrupt(record["portals"]["branches"]["1,1"], damage)
                    path = Path(root) / "bad.json"
                    path.write_text(encode(record))
                    with self.assertRaises(ValueError):
                        portal_audit.audit(path)

    def test_cap_and_cubic(self):
        for name in ("cap", "cubic"):
            b = self.reports[name]["portals"]["branches"]
            self.assertTrue(all(t["status"] == "EXCLUDED" and t["splits"] == 0 for t in b.values()))
        self.assertEqual(self.reports["chen"]["portals"]["branches"]["1,-1"]["status"], "EXCLUDED")
