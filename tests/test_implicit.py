"""Exercise implicit laws, dependence within boxes and shared fits between rows."""

import json
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from random import Random

from physics_cas import commands, implicit, implicit_lean, lab, workflow
from physics_cas.enclose_family import Band
from physics_cas.implicit_boxes import coarse, compile_box, intersect, restrict
from physics_cas.implicit_models import Model, interval, library
from physics_cas.implicit_search import FULL, fit, forecast
from research.implicit_checks import HIGH, LOW, strip
from research.implicit_inputs import ROOT, galaxies, load

MIX = Model((1, 1), ((0, 0), (0, 2)))


def boxes(values):
    return [tuple(map(interval, v)) for v in values]


class Tests(unittest.TestCase):
    def test_supports(self):
        catalog = list(library(2, 3))
        self.assertEqual(len(catalog), 235)
        self.assertEqual(len(set(catalog)), 235)
        self.assertEqual(sum(len(v.rhs) == 1 for v in catalog), 10)
        self.assertNotIn(Model((0, 2), ((2, 0),)), catalog)
        for m in library(3, 2):
            for v in zip(m.lhs, *m.rhs, strict=True):
                self.assertEqual(min(v), 0)
                self.assertGreater(max(v), 0)

    def test_cuts_touch_and_split(self):
        # min(3t,3(1-t)) <= 1.
        result = restrict((FULL,), ((3, 0), (0, 3)), ((Q(1), Q(1)),))
        self.assertEqual(result, (Band(Q(0), Q(1, 3)), Band(Q(2, 3), Q(1))))
        self.assertEqual(
            restrict(result, ((Q(0), Q(1)),), ((Q(2, 3), Q(2, 3)),))[0], Band(Q(1, 3), Q(1, 3))
        )
        self.assertEqual(restrict((FULL,), ((0, 1),), ((0, 0),)), ())

    def test_cuts_match_direct_evaluation(self):
        rng = Random(718)
        for _ in range(60):
            low, high = [
                [(Q(rng.randrange(7)), Q(rng.randrange(7))) for _ in range(3)] for _ in range(2)
            ]
            actual = restrict((FULL,), low, high)
            for i in range(1, 26):
                t = Q(i, 26)
                self.assertEqual(
                    any(r.contains(t) for r in actual),
                    min(t * a + (1 - t) * b for a, b in low)
                    <= max(t * a + (1 - t) * b for a, b in high),
                )

    def test_multivariate_enclosures(self):
        box = tuple(Band(Q(1), Q(v)) for v in [2, 3, 4])
        for p, q in [((1, -2, 1), (-2, 1, -1)), ((1, 2, 0), (1, 2, 2)), ((0, 1, -1), (0, -1, 0))]:
            outer, inner = compile_box(p, q, box, 2)
            for t in (Q(1, 3), Q(2, 3)):
                bound = outer.at(t)
                for xs in product(*[(r.lo, r.mid, r.hi) for r in box]):
                    a, b = (prod(x**n for x, n in zip(xs, m, strict=True)) for m in (p, q))
                    v = t * a + (1 - t) * b
                    self.assertTrue(bound.contains(v) and inner.at(t).contains(v))
                self.assertEqual(bound.meet(inner.at(t)), inner.at(t))

    def test_interval_dependency_matters(self):
        data, _ = implicit.prepare(load("cylinder") | {"tube": load("profile")})
        model = list(data.library)[167]
        rows = list(data.train.values())
        self.assertTrue(intersect([coarse(*model.powers, r) for r in rows], (FULL,)))
        self.assertIsNone(fit(model, rows, 1))

    def test_distinct_response_branches(self):
        fit0 = fit(MIX, boxes([("5/2", "1/2"), ("10/3", "3")]), 1)
        self.assertEqual(fit0.point["coefficients"], ["1", "1"])
        span = boxes([("5/2", ["1/4", "3"])])[0]
        result = forecast(fit0, span, 1, 7)
        for channel in ("family", "frozen"):
            small, large = map(Band.parse, result[channel])
            self.assertTrue(small.contains(Q(1, 2)) and large.contains(Q(2)))
            self.assertTrue(small.hi < 1 < large.lo)

    def test_bernstein_refinement_can_resolve_inner_contact(self):
        data = boxes([("5/2", "1/2"), ("10/3", "3"), ("2", ["1/2", "3/2"])])
        self.assertIsNone(fit(MIX, data, 1).point)
        self.assertIsNotNone(fit(MIX, data, 2).point)

    def test_case_with_three_variables(self):
        r = implicit.study(
            {
                "variables": ["x", "y", "z"],
                "degree": 1,
                "train": [["s", "1", "1", "5"], ["t", "1", "2", "8"], ["u", "3", "1", "9"]],
            }
        )
        self.assertEqual(r["remaining"], 1)
        m = next(iter(r["models"].values()))
        self.assertEqual(m["law"], "z = c1*y + c2*x")
        self.assertEqual(m["training"]["bounds"], [["3", "3"], ["2", "2"]])

    def test_calibration_is_frozen(self):
        spec = load("cylinder") | {"tube": load("profile")}
        prior = implicit.study(spec)
        self.assertEqual(prior["remaining"], 3)
        self.assertEqual(prior["mixture"]["point"]["electric_fraction"], "11/336")
        self.assertEqual(prior["mixture"]["point"]["gain"], "5/4")
        for outcome, status in [("fields", "witness"), ("drift", "excluded")]:
            new = implicit.observe(prior, load(outcome))
            self.assertEqual(new["models"], prior["models"])
            self.assertEqual(new["mixture"]["point"], prior["mixture"]["point"])
            self.assertEqual(new["mixture"]["control"]["frozen"], status)
        self.assertNotIn("validation", prior)

    def test_real_joint_conflict(self):
        r = implicit.study(load("galaxies") | load("odd"))
        v = r["validation"]
        self.assertEqual(v["frozen"], [])
        self.assertEqual(v["joint"], ["163"])
        self.assertEqual(v["joint_only_exclusions"], ["169"])
        self.assertEqual(
            v["models"]["169"]["joint"]["conflict"],
            {"rows": ["b02", "b07", "b13"], "proper_subsets_witnessed": True},
        )
        self.assertFalse(strip(LOW)["overlap"])
        self.assertTrue(strip(HIGH)["overlap"])
        self.assertIn("Implicit.crossing", implicit_lean.certificate(r))

    def test_unmeasured_training_prefix(self):
        path = ROOT / "examples/workflow/implicit.toml"
        a = workflow.run(path, through="galaxies")
        self.assertNotIn("fields", a["results"])
        self.assertNotIn("validation", a["results"]["galaxies"])
        a["results"]["cylinder"]["remaining"] = 1
        with self.assertRaisesRegex(ValueError, "сохранённая часть"):
            workflow.run(path, prior=a)

    def test_replay_and_tampering(self):
        r = implicit.study(load("all"))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "run.json"
            path.write_text(lab.encode(r))
            self.assertTrue(commands.replay_one(path)["ok"])
            data = json.loads(path.read_text())
            data["models"]["163"]["training"]["point"]["theta"] = "1"
            path.write_text(lab.encode(data))
            self.assertFalse(commands.replay_one(path)["ok"])

    def test_unbounded_degree_threshold(self):
        for rho, status in ((LOW, "excluded"), (HIGH, "complete")):
            spec = load("all") | {"train": galaxies(rho), "degree": 1}
            r = implicit.study(spec)
            self.assertEqual(r["remaining"], 0)
            proof = r["limits"]["training"]
            self.assertEqual(proof["status"], status)
            self.assertEqual(proof["tested"], [1, 1])
            for cut in ("p_cut", "r_cut"):
                self.assertGreater(Q(proof[cut]["ratio"]), 1)
        self.assertTrue(Band.parse(proof["models"]["1,1"]["range"]).contains(Q("1.1182")))

    def test_general_limits_and_budget(self):
        rows = []
        for t in (3, 4, 5, 6):
            x = Q(1, t * t * (t - 2))
            rows.append(["a" + str(t), str(x), str(t * x)])
        spec = {"variables": ["x", "y"], "degree": 1, "limits": [2, 3, "2"], "train": rows}
        proof = implicit.study(spec)["limits"]["training"]
        self.assertEqual(proof["status"], "complete")
        self.assertEqual(proof["models"]["1,1"]["range"], ["1", "1"])
        excluded = implicit.study(spec | {"train": rows + [["e", "1", "2"]]})["limits"]["training"]
        self.assertEqual(excluded["above_line"], "e")
        # Equal scales give no strict ratio for eliminating the large powers.
        unresolved = implicit.study(spec | {"train": [["a", "1", "3"], ["b", "1", "3"]]})
        self.assertEqual(unresolved["limits"]["training"]["status"], "unresolved")
        for wrong in ([2, 4, "1"], [1, 2, "0"], [2, 1, "1"], [1, 2]):
            with self.assertRaises(ValueError):
                implicit.study(spec | {"limits": wrong})

    def test_inputs(self):
        base = load("galaxies")
        for wrong in [
            {"variables": ["x", "x"]},
            {"degree": False},
            {"depth": 20},
            {"train": []},
            {"opened": {}},
            {"pieces": 0},
            {"foo": "1"},
            {"degree": 0},
            {"variables": ["x", "c1"]},
            {"probes": [["x", "0", "1"]]},
            {"train": [["a", "1", "2"], ["a", "3", "2"]]},
            {"opened": load("odd")["opened"] | {"b01": ["0.01", "0.2"]}},
        ]:
            with self.subTest(change=wrong), self.assertRaises(ValueError):
                implicit.study(base | wrong)
        with self.assertRaises(ValueError):
            implicit.observe(implicit.study(base | load("odd")), load("odd"))
