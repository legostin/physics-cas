"""Functional-law discovery, continuum and adversarial design contracts."""

import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

from physics_cas import exchange, relation_audit, relations
from physics_cas.relation_fit import fit
from physics_cas.scale_laws import Law, Observation, generate, price
from research.relation_checks import CASES, ROOT, controls, experiment


def trial(name):
    return experiment(name)["relations"]


def archived(name):
    return json.loads((ROOT / f"reports/relations/{name}.json").read_text())


class RelationTests(unittest.TestCase):
    def test_release(self):
        reports = {}
        for name in CASES:
            run = exchange.replay(ROOT / f"reports/relations/{name}.json")
            self.assertEqual(run.report["input"], experiment(name))
            self.assertEqual(
                run.certificate(), (ROOT / f"examples/relations/{name}.lean").read_text()
            )
            reports[name] = relation_audit.verify(run.report)
        expected = json.loads((ROOT / "reports/relations/controls.json").read_text())
        self.assertEqual(expected, controls(reports))

    def test_grammar_and_power_inverse(self):
        laws = list(generate(4, 3, 2))
        self.assertEqual(len(laws), 27)
        self.assertEqual(len(set(laws)), 27)
        for law in generate(2, 5, 6):
            self.assertGreaterEqual(min(law.inverse()), 0)
            self.assertEqual(sum(law.inverse()), 1)
            self.assertEqual(law.source(Q(3), None), 3 / law.moment(1))
            if law.powers:
                for n in range(7):
                    self.assertEqual(
                        law.moment(n),
                        law.scale**n * sum(a * Q(k, k + n) for k, a in law.residues()),
                    )
        self.assertEqual(Law(Q(1), (1, 2)).inverse(), [0, 0, 1])

    def test_integral_is_continuous_across_knots(self):
        for law in generate(2, 5, 6):
            for x in (Q(0), None, Q(7, 4)):
                obs = Observation(True, x)
                for h in (None, Q(1, 100), law.scale * Q(7, 4), Q(11, 4)):
                    self.assertEqual(obs.evaluate(law, h), relation_audit.hinge(law, obs, h))

    def test_missing_hinge_is_recovered(self):
        width, laws, rows, hold, *_ = relations._read(trial("recover"))
        law = next(l for l in laws if l.name() == "T1 T2")
        self.assertEqual(fit(width, [law], rows + hold, rounds=0)["status"], "UNRESOLVED")
        result = fit(width, [law], rows + hold)
        self.assertEqual(result["status"], "WITNESS")
        self.assertGreater(result["steps"], 0)
        self.assertTrue(all(Q(h) > 0 for h, _ in result["models"][0]["hinges"]))

    def test_price_finds_interior_negative(self):
        # 1/8 - h + h² is positive at both endpoints.
        obs = [Observation(False, None), Observation(False, Q(0)), Observation(True, Q(1))]
        h, cover = price(Law(Q(1), (1,)), obs, [Q(1, 8), -1, 2], Q(1))
        self.assertIsNone(cover)
        self.assertEqual(h, Q(1, 2))
        h, cover = price(Law(Q(1), (1,)), obs, [Q(1, 4), -1, 2], Q(1))
        self.assertIsNone(h)
        self.assertEqual(len(cover["sections"]), 2)

    def test_synthetic_inversion_and_holdout(self):
        spec = trial("recover")
        out = relations.search(spec)
        self.assertEqual(out["remaining"], ["T1 T2"])
        self.assertFalse(out["analytic"]["T1 T2"][0]["failed"])
        spec.pop("holdout")
        spec.pop("poles")
        before = relations.search(spec)
        self.assertEqual(len(before["remaining"]), 4)
        for k, v in out["programs"].items():
            self.assertEqual(v["train"], before["programs"][k]["train"])

    def test_pair_minimal_and_overlap(self):
        spec = trial("pair")
        plan = relations.search(spec)["design"]
        self.assertTrue(plan["minimal"])
        self.assertEqual(plan["plan"], [0, 1])
        self.assertEqual(
            [e["fit"]["status"] for e in plan["tests"]], ["EXCLUDED", "WITNESS", "WITNESS"]
        )
        for row in spec["queries"]:
            row[-1] = "1/2"
        plan = relations.search(spec)["design"]
        self.assertEqual(plan["overlap"], [0])
        self.assertFalse(plan["plan"])

    def test_shared_profile(self):
        row = ["F", "0", "0", "0", ["0", "1"]]
        second = ["F", "0", "0", "0", ["1", "0"]]
        out = relations.search({"width": "1", "depth": 0, "readings": [row], "holdout": [second]})
        self.assertEqual(out["programs"]["I"]["train"]["status"], "WITNESS")
        self.assertEqual(out["remaining"], [])

    def test_adversarial_data(self):
        for kwargs in (
            {"width": "0"},
            {"averages": 6},
            {"depth": True},
            {"denominator": 0},
            {"queries": [["A", "1", "-1"]]},
            {"queries": [["A", "2", "0"]]},
            {"readings": [["F", "0", "1", "0"]]},
            {"poles": [[["1", "0"]]]},
            {"readings": [["A", "0", "0", "1", ["1"]], ["A", "0", "0", "1", ["1", "0"]]]},
            {"replications": {"bad": []}},
            {"unknown": 0},
            {"envelope": ["2", "1", "1"]},
        ):
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                relations.search({**trial("pair"), **kwargs})

    def test_no_constraint_from_challenge_leaks_into_plan(self):
        spec = trial("pair")
        before = relations.search(spec)["design"]
        spec["challenge"] = [["A", "1", "1", "1"]]
        after = relations.search(spec)
        self.assertEqual(before, after["design"])
        self.assertTrue(all(t["status"] == "EXCLUDED" for t in after["challenge"].values()))

    def test_audit_without_simplex(self):
        with patch("physics_cas.relation_fit.maximize", side_effect=AssertionError):
            for name in CASES:
                relation_audit.verify(archived(name))

    def test_reject_tampering(self):
        for tag in (
            "dual",
            "section",
            "negative",
            "witness",
            "gap",
            "common",
            "coverage",
            "plan",
            "cost",
        ):
            bad = archived("pair")
            design = bad["relations"]["design"]
            t = design["tests"][0]["fit"]
            s = t["proofs"][1]["sections"]
            match tag:
                case "dual":
                    t["dual"][0][1] = "0"
                case "section":
                    s[1]["power"][0] = "1"
                case "negative":
                    s[1]["controls"][0] = "-1"
                case "witness":
                    design["tests"][1]["fit"]["models"][0]["constant"] = "7"
                case "gap":
                    t["rule"]["first_min"] = "0"
                case "common":
                    design["tests"][1]["fit"]["common"] = ["1"]
                case "coverage":
                    s.pop()
                case "plan":
                    design["plan"] = [0]
                case "cost":
                    t["functional"][0] = "4"
            with self.subTest(tag=tag), self.assertRaises(ValueError):
                relation_audit.verify(bad)

    def test_replay_rejects_different_measurement(self):
        bad = archived("pair")
        bad["input"]["relations"]["queries"][0][2] = "1/2"
        with tempfile.TemporaryDirectory() as folder:
            p = Path(folder) / "x.json"
            p.write_text(json.dumps(bad))
            with self.assertRaises(ValueError):
                exchange.replay(p)

    def test_robust_exclusion_and_widening(self):
        out = archived("monopole")["relations"]
        self.assertFalse(out["unresolved"])
        self.assertEqual(out["design"]["plan"], [2])
        law = "S1/2 T3"
        self.assertEqual(out["remaining"], [law, "S3/4 T1"])
        for key, status in [("desy070", "EXCLUDED"), ("double", "WITNESS")]:
            result = out["replications"][key][law]
            self.assertEqual(result["refit"]["status"], status)
            self.assertEqual(len(result["frozen"]), 2)
            self.assertTrue(
                all(bool(x["failed"]) == (status == "EXCLUDED") for x in result["frozen"])
            )

    def test_secant_and_alternate_radius(self):
        out = archived("monopole")["relations"]
        bound = out["envelope"]["S1/2 T3"]["desy070"]["tests"][0]
        self.assertTrue(bound["excluded"])
        factor = 6 * Q("0.1973269804") ** 2
        self.assertLess(Q(bound["slope_cap"]) * factor, Q("0.426051"))
        a, b = Q(1000, 1299) ** 2, Q(1000, 1088) ** 2

        def f(u):
            return (1 + Q(14, 15) * u) / (1 + Q(7, 5) * u) ** 2

        for radius in ("0.430", "0.431"):
            u = Q(radius) * Q(3, 8) / factor
            cap = ((b - u) * f(a) + (u - a) * f(b)) / (b - a)
            self.assertLess(cap, Q("0.42968"))
            if radius == "0.431":
                self.assertEqual(Q(bound["upper"]), cap)
        # Inversion requires the reference interval to cover x / scale.
        self.assertTrue(all(Q(t["x"]) < 1 for t in out["envelope"]["S1/2 T3"]["base"]["tests"]))

    def test_dense_conformal(self):
        r = archived("conformal")["relations"]["replications"]
        self.assertEqual(
            {k for k, t in r["dense"].items() if t["refit"]["status"] == "WITNESS"},
            {"S1/3", "S1/2 T3", "S2/3 T2"},
        )
        self.assertEqual(r["both"]["T1"]["refit"]["status"], "WITNESS")
        self.assertEqual(r["dense"]["T1"]["refit"]["status"], "EXCLUDED")
