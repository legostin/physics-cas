"""Independent checks on games, noise, unions, refitting and experimental cost."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random

from physics_cas import measure
from physics_cas.contrast import dot, minimax
from physics_cas.families import cheapest, contenders
from research.families_checks import geometry, sensitivity

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/families"
REPORTS = ROOT / "reports/families"


def load(name="lines"):
    return measure.load(EXAMPLES / f"{name}.toml")


def solve(d):
    return measure.experiment(d).report


class GameChecks(unittest.TestCase):
    def test_two_rows_oracle(self):
        """Maximize a lower envelope of lines at intersections and endpoints."""
        gen = Random(671)
        for _ in range(100):
            a, b = (
                [(gen.randint(-8, 8), gen.randint(-8, 8)) for i in range(gen.randint(1, 5))]
                for k in range(2)
            )
            lines = [(x + u, y + v) for (x, y), (u, v) in product(a, b)]
            points = {Q(0), Q(1)}
            for (x, y), (u, v) in combinations(lines, 2):
                if (s := x - y - u + v) and 0 <= (p := Q(v - y, s)) <= 1:
                    points.add(p)
            result = minimax(a, b)
            self.assertIsInstance(result.gap, Q)
            self.assertEqual(
                result.gap, max(min(p * x + (1 - p) * y for x, y in lines) for p in points)
            )
            self.assertEqual(min(dot(result.prices, x) for x in lines), result.gap)
            self.assertEqual(
                max(sum(w * (a[i][k] + b[j][k]) for i, j, w in result.mix) for k in range(2)),
                result.gap,
            )

    def test_cheapest_against_all_subsets(self):
        gen = Random(193)
        for _ in range(60):
            prices = {x: gen.randint(1, 6) for x in "abcdef"}
            cuts = [
                {"must_include_one_of": [k for k in prices if gen.randrange(2)]}
                for _ in range(gen.randrange(1, 15))
            ]
            possible = [
                (sum(prices[k] for k in s), n, s)
                for n in range(7)
                for s in combinations(prices, n)
                if all(set(s).intersection(v["must_include_one_of"]) for v in cuts)
            ]
            plan = cheapest(prices, cuts)
            if possible:
                best, _, names = min(possible)
                self.assertEqual(plan, {"cost": best, "probes": list(names)})
            else:
                self.assertIsNone(plan)


class Planning(unittest.TestCase):
    def test_only_joint_readout_separates(self):
        r = solve(load())
        self.assertEqual(r["plan"], {"cost": 2, "probes": ["early", "late"]})
        self.assertTrue(r["optimal_cost"])
        rule = r["pairs"][0]["rules"][0]
        self.assertEqual(rule["weights"], {"early": "1", "late": "-1"})
        self.assertEqual(rule["gap"], "1/2")
        self.assertEqual(rule["error_scale"], "2")
        self.assertEqual(r["pairs"][0]["overlap_from"]["error_scale"], "2")

    def test_cost_wins_over_probe_count(self):
        d = load()
        d["probes"]["far"]["cost"] = 2
        self.assertEqual(solve(d)["plan"]["probes"], ["far"])

    def test_tied_and_distinct_safety_factors(self):
        d = load()
        del d["probes"]["early"]
        d["models"] = {k: {"response": {"value": x}} for k, x in (("one", "t"), ("zero", "0"))}
        d["families"]["robust"] = True
        d["probes"]["far"]["cost"] = 1
        d["probes"]["far"]["error"] = "2"
        self.assertEqual(solve(d)["plan"]["probes"], ["late"])
        d["probes"]["far"]["error"] = "1"
        r = solve(d)
        self.assertFalse(r["robustness"]["strict_winner"])
        self.assertEqual(r["robustness"]["separates_below"], "4")

    def test_calibration_is_shared_within_a_fit(self):
        d = load()
        d["models"] = {"left": {"response": {"value": "0"}}, "right": {"response": {"value": "t"}}}
        d["bias"] = {"first": "3", "second": "3"}
        del d["probes"]["far"]
        for p in d["probes"].values():
            p["instrument"] = "first"
        self.assertEqual(solve(d)["plan"]["cost"], 2)
        d["probes"]["late"]["instrument"] = "second"
        r = solve(d)
        self.assertEqual(r["status"], "OVERLAP")
        a, b = r["common_outcome"]["points"]
        self.assertNotEqual(a["values"], b["values"])
        self.assertFalse(r["common_outcome"]["must_include_one_of"])

    def test_nested_families_have_common_parameter(self):
        d = load()
        d["models"]["rising"] = {
            "bounds": {"c": ["-1", "1"], "m": ["0", "1"]},
            "response": {"value": "c+m*t"},
        }
        d["observed"] = {"early": "0"}
        r = solve(d)
        self.assertEqual(r["status"], "OVERLAP")
        hit = r["common_outcome"]
        self.assertEqual(set(hit["readings"]), {"late", "far"})
        for k, y in hit["readings"].items():
            for model, pt in zip(hit["models"], hit["points"], strict=True):
                c, *slope = map(Q, pt["values"])
                expected = c + sum(slope) * Q(d["probes"][k]["at"])
                self.assertLessEqual(abs(expected - Q(y)), Q(1, 8))

    def test_closed_noise_boundary_and_zero_noise(self):
        d = load()
        del d["probes"]["far"]
        for p in d["probes"].values():
            p["error"] = "1/4"
        self.assertEqual(solve(d)["status"], "OVERLAP")
        for p in d["probes"].values():
            p["error"] = "0"
        r = solve(d)
        self.assertEqual(r["pairs"][0]["separates_below"], "oo")
        self.assertNotIn("overlap_from", r["pairs"][0])

    def test_exact_known_inputs(self):
        d = load()
        d["scenes"]["run"] = {"rate": "1/2"}
        d["models"]["rising"]["response"]["value"] = "b+2*t*rate"
        self.assertEqual(solve(d)["cost_floor"], 2)

    def test_no_remaining_probe(self):
        d = load()
        d["probes"] = {"early": d["probes"]["early"]}
        d["observed"] = {"early": "0"}
        self.assertEqual(solve(d)["status"], "OVERLAP")
        d["observed"]["early"] = "6"
        self.assertEqual(solve(d)["status"], "REJECTED")

    def test_nonconvex_union(self):
        d = load("islands")
        r = solve(d)
        self.assertEqual(r["plan"], {"probes": ["finish"], "cost": 1})
        rules = r["pairs"][0]["rules"]
        self.assertEqual({q["weights"]["finish"] for q in rules}, {"-1", "1"})
        cover = [pair for rule in rules for pair in product(*rule["cells"])]
        self.assertCountEqual(cover, [(0, i) for i in range(len(r["families"]["ray"]["cells"]))])
        self.assertFalse(r["families"]["arch"]["coordinates"])

    def test_enclosure_is_not_a_witness(self):
        d = load("islands")
        d["families"] = {"depth": 0}
        run = measure.experiment(d)
        self.assertEqual(run.report["status"], "UNRESOLVED")
        self.assertNotIn("common_outcome", run.report)
        with self.assertRaises(ValueError):
            run.certificate()
        d["families"]["depth"] = 1
        r = solve(d)
        self.assertEqual(r["status"], "PLANNED")
        self.assertFalse(r["optimal_cost"])
        self.assertEqual(r["cost_floor"], 0)

    def test_singular_flow_does_not_exclude(self):
        d = load("islands")
        d["models"]["ray"]["lab"]["rates"][0] = "1/a"
        d["families"]["depth"] = 0
        r = solve(d)
        self.assertEqual(r["status"], "UNRESOLVED")
        self.assertEqual(len(r["survivors"]), 2)
        self.assertIn("ОДУ", r["reason"])

    def test_limits(self):
        d = load()
        d["families"] = {"max_games": 1}
        r = solve(d)
        self.assertEqual(r["status"], "UNRESOLVED")
        self.assertIn("лимит", r["reason"])
        self.assertIsNone(r["plan"])

    def test_invalid(self):
        for expr in ("b^2", "b/b", "1/t+b", "t", "b/(1+b)", "__import__('os')"):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                d = load()
                d["models"]["flat"]["response"]["value"] = expr
                solve(d)
        for spec in (
            {"max_games": True},
            {"robust": "yes"},
            {"budget": 0},
            {"bounds": {}},
            {"depth": 17},
        ):
            with self.subTest(spec=spec), self.assertRaises(ValueError):
                solve(load() | {"families": spec})
        with self.assertRaises(ValueError):
            solve(load() | {"scan": {}})
        with self.assertRaises(ValueError):
            d = load()
            d["probes"]["early"]["error"] = "0"
            solve(d | {"families": {"robust": True}})

    def test_robust_optimum_matches_all_projections(self):
        run = measure.experiment(load("bao"))
        r = run.report
        result = geometry(run)
        self.assertEqual(len(result), 84)
        self.assertEqual(sum(Q(v) > 1 for v in result.values()), 3)
        best = max(result, key=lambda k: Q(result[k]))
        self.assertEqual(set(best.split()), set(r["plan"]["probes"]))
        report = r["robustness"]
        self.assertEqual(report["unique_at"], "6/5")
        self.assertTrue(report["strict_winner"])
        future = tuple(p for k, p in run.probes.items() if k not in run.observed)
        self.assertEqual(
            len(list(contenders(future, 3, r["counterexamples"]))), len(report["challengers"]) + 1
        )

    def test_conditional_on_old_errors(self):
        self.assertEqual(sensitivity(1).report["survivors"], ["inverse"])
        self.assertEqual(sensitivity(3).report["status"], "OVERLAP")

    def test_reports_and_generated_proofs(self):
        for name in ("lines", "islands", "bao", "wide", "couplings"):
            with self.subTest(name=name):
                run = measure.replay(REPORTS / f"{name}.json")
                self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())

    def test_command_and_tamper_detection(self):
        with (
            tempfile.TemporaryDirectory() as temp,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            path = Path(temp) / "result.json"
            proof = path.with_suffix(".lean")
            self.assertEqual(
                measure.main(
                    [
                        str(EXAMPLES / "lines.toml"),
                        "--json",
                        str(path),
                        "--emit",
                        str(proof),
                        "--bounds",
                    ]
                ),
                0,
            )
            self.assertEqual(proof.read_text(), (EXAMPLES / "lines.lean").read_text())
            self.assertEqual(
                measure.main(["--resume", str(path), "--read", "early=0", "--read", "late=1"]), 0
            )
            r = json.loads(path.read_text())
            r["pairs"][0]["rules"][0]["gap"] = "2"
            path.write_text(json.dumps(r))
            self.assertEqual(measure.main(["--replay", str(path)]), 1)
