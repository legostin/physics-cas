"""Joint source consistency, hidden directions, calibration and replay."""

import json
import tempfile
import unittest
from itertools import permutations
from pathlib import Path
from random import Random
from unittest.mock import patch

import sympy as sp

from physics_cas import exchange, gram, matter
from physics_cas.bands import dot
from physics_cas.identities import Unresolved
from physics_cas.lab import encode
from research.network_checks import CASES, EXAMPLES, ROOT, controls, experiment


def solve(d):
    return exchange.experiment(d).report


class GramTests(unittest.TestCase):
    def test_random_exact_minimum(self):
        rng = Random(170)
        for n in range(1, 5):

            def vector(n=n):
                return tuple(sp.Rational(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(n))

            for m in (1, 2, 3, 6):
                for count in range(5):
                    q = {i: vector() for i in range(m)}
                    modes = [
                        matter.Mode(vector(), sp.Integer(i), sp.Integer(i + 1))
                        for i in range(count)
                    ]
                    p = {s: gram.response(modes, x) for s, x in q.items()}
                    result = gram.factors(q, dict(reversed(list(p.items()))))
                    self.assertEqual(len(result), sp.Matrix(list(p.values())).rank())
                    for s, charge in q.items():
                        self.assertEqual(p[s], gram.response(result, charge))
                    if m == 2:
                        self.assertEqual(len(result), len(matter.synthesize(q, p)))

    def test_signed_obstructions_any_anchor(self):
        q = {"A": (0, 0), "B": (1, 0), "C": (0, 1)}
        for kind, p in [
            ("negative", [(0, 0), (1, -2), (-2, 1)]),
            ("negative", [(0, 0), (1, -11), (-11, 100)]),
            ("negative", [(0, 0), (0, 1), (1, 0)]),
            ("reciprocity", [(0, 0), (1, 2), (-2, 1)]),
            ("flat", [(1, 0), (2, -1), (0, 1)]),
        ]:
            points = dict(zip(q, p, strict=True))
            for order in permutations(q):
                failure = gram.factors({s: q[s] for s in order}, points)
                self.assertEqual(failure.kind, kind)
                w = failure.weights
                self.assertEqual(sum(w), 0)

                def weighted(v, values, order=order):
                    return gram.combination(v, [values[s] for s in order])

                h = weighted(w, q)
                f = weighted(w, points)
                if kind == "negative":
                    self.assertLess(dot(h, f), 0)
                if kind == "reciprocity":
                    self.assertNotEqual(
                        dot(h, weighted(failure.other, points)), dot(f, weighted(failure.other, q))
                    )
                if kind == "flat":
                    self.assertEqual(dot(h, f), 0)
                    self.assertNotEqual(dot(h, points[order[0]]), 0)

    def test_flat_must_also_have_zero_response_difference(self):
        q = {0: (0, 0, 0), 1: (1, 0, 0), 2: (0, 1, 0)}
        p = {0: (0, 0, 0), 1: (1, -1, 0), 2: (-1, 1, 1)}
        self.assertEqual(gram.factors(q, p).kind, "flat")

    def test_bad_dimensions(self):
        for p in ({}, {1: (1,)}, {0: (1, 2)}, {0: (0.5,)}):
            with self.assertRaises(ValueError):
                gram.factors({0: (0,)}, p)

    def test_unmeasured_hidden_cone(self):
        q = {0: (0, 0, 0), 1: (1, 0, 0)}
        for r in ((0, 1, 1), (0, 1, 100), (0, -1, 100)):
            h = (1, 1, 23)
            rays = gram.unmeasured(q, h, r)["rays"]
            self.assertEqual(set(rays), {-1, 1})
            for sign, v in rays.items():
                self.assertEqual(v[0], 0)
                self.assertGreater(sign * dot(v, h) * dot(v, r), 0)
        self.assertEqual(set(gram.unmeasured(q, (0, 1, 0), (1, -1, 0))["rays"]), {-1})

    def test_automatic_intersection_rank(self):
        q = {0: (0, 0, 0), 1: (1, 0, 0), 2: (0, 1, 0), 3: (1, 1, 0)}
        rows = [(1, 0, 1), (0, 1, 2), (0, 0, 1), (0, 0, 3)]
        links = list(gram.links(q, rows))
        self.assertEqual(len(links), 2)
        for coeff, row in links:
            self.assertEqual(gram.combination(coeff, rows), row)
            self.assertEqual(row[2], 0)
        self.assertFalse(list(gram.links({0: q[0]}, rows)))


class NetworkTests(unittest.TestCase):
    def test_minimum_and_mixed_sources(self):
        r = solve(experiment("three"))
        self.assertEqual(r["network"]["minimum"], 3)
        f = r["forecasts"]["cax"]
        self.assertEqual(f["status"], "EXACT")
        self.assertEqual(
            f["intervals"][0], {key: {"value": "0", "included": True} for key in ("lower", "upper")}
        )

    def test_equal_charge_and_collinear_sources(self):
        d = experiment("negative")
        for j in (0, 2):
            d["composition"]["C"] = {"x": str(j), "y": "0"}
            self.assertEqual(solve(d)["network"]["status"], "INCOMPATIBLE")
            for key, val in (("cx", j), ("cy", -2 * j)):
                d["observations"][key]["band"] = [str(val)] * 2
            self.assertEqual(solve(d)["network"]["minimum"], 1)

    def test_tight_boundary_in_one_split_and_budget(self):
        m = experiment("negative")
        for k in ("by", "cx"):
            m["observations"][k]["band"] = ["-5", "-1"]
        m["network"]["budget"] = 0
        self.assertEqual(solve(m)["network"]["status"], "UNRESOLVED")
        m["network"]["budget"] = 1
        r = solve(m)["network"]
        self.assertEqual(r["status"], "COMPATIBLE")
        self.assertEqual(r["trace"][0]["weights"], ["-2", "1", "1"])
        self.assertEqual(r["example"]["observations"]["cx"], "-1")
        self.assertNotIn("minimum", r)

    def test_open_unproved_projection(self):
        m = experiment("three")
        del m["observations"]["caz"]
        m["forecasts"]["z"] = {"source": "C", "response": {"z": "1"}}
        item = solve(m)["forecasts"]["z"]
        self.assertEqual(item["status"], "UNRESOLVED")
        self.assertNotIn("intervals", item)

    def test_elimination_limit(self):
        with patch("physics_cas.network.StrictRegion", side_effect=Unresolved("size")):
            run = exchange.experiment(experiment("negative"))
        self.assertEqual(run.report["network"]["status"], "UNRESOLVED")
        with self.assertRaises(ValueError):
            run.certificate()

    def test_shared_scale_across_sources(self):
        r = solve(experiment("calibration"))
        self.assertEqual(r["network"]["status"], "INCOMPATIBLE")
        for k, value in [("check_a", "-1/2"), ("check_b", "-2")]:
            for e in r["forecasts"][k]["intervals"][0].values():
                self.assertEqual(e, {"value": value, "included": True})

    def test_unmeasured_source_interpolation_and_offset(self):
        d = experiment("calibration")
        del d["observations"]["ka"]
        d["composition"]["C"] = {"x": "2"}
        d["forecasts"] = {"k": {"source": {"A": "-2", "C": "3"}, "clock": {"x": "1"}}}
        f = solve(d)["forecasts"]["k"]
        self.assertFalse(f["mapping"]["swap"])
        self.assertEqual(f["example"]["prediction"], "-7/2")
        self.assertEqual(f["intervals"][0]["upper"]["value"], "-7/2")

    def test_one_source_both_signs(self):
        d = experiment("negative")
        d["observations"] = {"x": d["observations"]["ax"]}
        d["forecasts"] = {"y": {"source": "B", "response": {"y": "1"}}}
        f = solve(d)["forecasts"]["y"]
        self.assertEqual(set(f["rays"]), {"1", "-1"})
        self.assertEqual(f["status"], "EXACT")
        self.assertTrue(all(edge["value"] is None for edge in f["intervals"][0].values()))

    def test_shared_factor_changes_clock_but_not_fall(self):
        d = experiment("lunar")
        d["network"]["scales"] = {"q": ["1/2", "9"], "alpha": ["2", "3"]}
        r = solve(d)
        ref = solve(experiment("fixed"))
        self.assertEqual(r["links"][0]["intervals"], ref["links"][0]["intervals"])
        for k in ("lower", "upper"):
            self.assertEqual(
                2 * sp.Rational(r["forecasts"]["optical"]["intervals"][0][k]["value"]),
                sp.Rational(ref["forecasts"]["optical"]["intervals"][0][k]["value"]),
            )

    def test_link_requires_same_input_and_same_source(self):
        for flag in ("source", "omit"):
            d = experiment("lunar")
            d["forecasts"]["L"][flag] = "Moon" if flag == "source" else ["llr"]
            self.assertFalse(solve(d)["links"])

    def test_invalid_experiments(self):
        for key, value in [
            ("network", {"budget": True}),
            ("network", {"scales": {"q": ["0", "1"]}}),
            ("network", {"scales": {"typo": ["1", "2"]}}),
            ("models", {}),
            ("observations", {}),
            ("forecasts", {"f": {"source": "Earth", "clock": {"alpha": "1", "q": "1"}}}),
            (
                "observations",
                {"f": {"source": {"Sun": "0"}, "fall": {"q": "1"}, "band": ["0", "1"]}},
            ),
            (
                "observations",
                {"f": {"source": "Earth", "contrast": ["Moon", "Mars"], "band": ["0", "1"]}},
            ),
            ("forecasts", {"f": {"source": "Earth", "response": {"q": "1"}, "omit": ["oops"]}}),
        ]:
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                solve({**experiment("lunar"), key: value})

    def test_replay_and_mutation(self):
        reports = {}
        for name in CASES:
            path = ROOT / f"reports/network/{name}.json"
            run = exchange.replay(path)
            self.assertEqual(run.report["input"], experiment(name))
            self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())
            reports[name] = run.report
        self.assertEqual(
            controls(reports), json.loads((ROOT / "reports/network/controls.json").read_text())
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad.json"
            reports["lunar"]["links"][0]["coefficients"]["L"] = "0"
            path.write_text(encode(reports["lunar"]))
            with self.assertRaisesRegex(ValueError, "расходится"):
                exchange.replay(path)
