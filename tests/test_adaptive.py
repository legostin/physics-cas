"""Projection, adversarial policies, automated variants and exact two-step limits."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from random import Random

from physics_cas import adaptive, measure, projection
from physics_cas.contrast import Limit
from physics_cas.precision import Section, critical, switching
from physics_cas.variants import expand
from research.adaptive_checks import sample, scaled

ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "reports/adaptive"


def finite(rows, cost, noise):
    keys = [f"p{i}" for i in range(len(cost))]
    models = {
        f"m{i}": {"response": dict(zip(keys, map(str, row), strict=True))}
        for i, row in enumerate(rows)
    }
    return {
        "kind": "response",
        "families": {"adaptive": True},
        "models": models,
        "scenes": {"lab": {}},
        "probes": {
            k: {"at": "0", "scene": "lab", "channel": k, "error": str(e), "cost": c}
            for k, c, e in zip(keys, cost, noise, strict=True)
        },
    }


def oracle(rows, prices, noise):
    """All readouts for integer intervals reduce to the endpoint grid.

    Every common intersection includes an integer, and gaining extra surviving
    models can only make identification harder.
    """

    @cache
    def cost(models, menu):
        if len(models) < 2:
            return 0
        plans = []
        for p in menu:
            left = tuple(q for q in menu if q != p)
            replies = {y for m in models for y in (rows[m][p] - noise[p], rows[m][p] + noise[p])}
            values = [
                cost(tuple(m for m in models if abs(rows[m][p] - y) <= noise[p]), left)
                for y in replies
            ]
            if None not in values:
                plans.append(prices[p] + max(values))
        return min(plans, default=None)

    return cost(tuple(range(len(rows))), tuple(range(len(prices))))


class Polyhedra(unittest.TestCase):
    def test_singleton_and_equality_substitution(self):
        work = projection.Work(50)
        p = projection.simplify(
            [
                projection.normalize(row, b)
                for row, b in (
                    ((1, -1), 2),
                    ((-1, 1), -2),
                    ((1, 1), 4),
                    ((-1, -1), -4),
                    ((0, 1), 8),
                )
            ]
        )
        self.assertEqual(projection.witness(p, 2, work), (3, 1))
        reduced = projection.eliminate(p, 1, work)
        self.assertTrue(projection.contains(reduced, (3, 0)))
        self.assertFalse(projection.contains(reduced, (4, 0)))
        self.assertIsNone(projection.witness(projection.simplify((*p, ((1, 0), F(2)))), 2, work))

    def test_empty_and_unbounded(self):
        self.assertEqual(projection.witness((), 0, projection.Work(5)), ())
        self.assertIsNone(projection.simplify([((0,), F(-1))]))
        self.assertIsNone(projection.simplify([((1,), F(2)), ((-1,), F(-3))]))
        self.assertEqual(projection.witness((((-1,), F(-2)),), 1, projection.Work(5)), (2,))
        with self.assertRaises(Limit):
            projection.Work(1).charge(2)

    def test_interval_unions_need_a_shared_reading(self):
        def interval(x):
            return Section(((F(x), F(1)),), ((F(x), F(1)),), F(0), ())

        groups = {
            0: [interval(0), interval(6)],
            1: [interval(6), interval(12)],
            2: [interval(0), interval(12)],
        }
        s, x = critical(groups, projection.Work(100))
        self.assertEqual((s, x), (3, 3))
        rules = switching(groups, s, ["a", "b", "c"])
        self.assertEqual([r["probe"] for r in rules], ["b", "c", "a"])

    def test_lower_dimensional_planar_projection(self):
        from physics_cas.discrimination import Corner

        pts = [Corner(0, (), (F(v), F(2 * v)), (F(0), F(0))) for v in range(-2, 3)]
        poly = adaptive.planar(pts, (0, 1), projection.Work(500))
        self.assertTrue(projection.contains(poly, (2, 4)))
        self.assertFalse(projection.contains(poly, (1, 1)))

    def test_integer_variants_are_deterministic(self):
        d = {"response": {"x": "{b}+a*t^{n}"}, "vary": {"n": [-2, 0], "b": [0, 1]}}
        rows, origin = expand([("power", d)])
        self.assertEqual(len(rows), 4)
        self.assertEqual(origin["power_b_p1_n_m2"]["model"]["response"]["x"], "(1)+a*t^(-2)")
        self.assertEqual(rows, expand([("power", d | {"vary": {"b": [1, 0], "n": [0, -2]}})])[0])

    def test_bad_templates(self):
        for values in ([0, 0], [True], [13], ["1"], [], {}):
            with self.assertRaises(ValueError):
                expand([("x", {"response": {"x": "{n}"}, "vary": {"n": values}})])
        for eq in ("n", "{m}"):
            with self.assertRaises(ValueError):
                expand([("x", {"response": {"x": eq}, "vary": {"n": [1]}})])
        with self.assertRaises(ValueError):
            expand([("x", {"response": {"x": "{n}"}, "vary": {"n": [1]}}), ("x_n_p1", {})])


class Policies(unittest.TestCase):
    def test_random_games_vs_independent_integer_oracle(self):
        rand = Random(8431)
        for _ in range(35):
            rows = [[rand.randrange(5) for _ in range(4)] for _ in range(5)]
            prices = [rand.randint(1, 6) for _ in range(4)]
            noise = [rand.randrange(2) for _ in range(4)]
            expected = oracle(rows, prices, noise)
            r = measure.experiment(finite(rows, prices, noise)).report
            if expected is None:
                self.assertEqual(r["status"], "OVERLAP")
            else:
                self.assertEqual(r["adaptive"]["cost"], expected)
                self.assertEqual(r["adaptive"]["cost_floor"], expected)
                self.assertEqual(r["adaptive"]["obstruction"]["budget"], expected - 1)

    def test_weighted_strategy(self):
        d = sample("tree")
        for k, p in d["probes"].items():
            p["cost"] = 3 if k == "root" else 2
        r = measure.experiment(d).report
        self.assertEqual((r["plan"]["cost"], r["adaptive"]["cost"]), (15, 7))
        self.assertTrue(r["adaptive"]["optimal_cost"])

    def test_three_levels_with_fixed_calibration(self):
        run = measure.experiment(sample("tree"))
        self.assertEqual(run.report["adaptive"]["cost"], 3)
        read = ["root=1", "right=0", "rl=1"]
        self.assertEqual(adaptive.follow(run, read[:2])["next"], "rl")
        self.assertEqual(adaptive.follow(run, read)["survivors"], ["code_b_p1_r_p1_s_p0"])
        with self.assertRaises(ValueError):
            adaptive.follow(run, ["left=1"])
        self.assertEqual(adaptive.follow(run, ["root=2"])["status"], "REJECTED")
        self.assertEqual(adaptive.follow(run, ["root=6/5", "right=-1/5"])["status"], "REJECTED")

    def test_continuous_and_both_sides_of_switch(self):
        d = scaled(sample("sky"), F(1, 2))
        run = measure.experiment(d)
        self.assertEqual((run.report["plan"]["cost"], run.report["adaptive"]["cost"]), (3, 2))
        self.assertEqual(adaptive.follow(run, ["z35=17"])["next"], "z230")
        self.assertEqual(adaptive.follow(run, ["z35=18"])["next"], "z65")
        self.assertEqual(adaptive.follow(run, ["z35=20"])["survivors"], ["inverse"])
        rule = run.report["two_step"]["lower"]["adaptive"]["z35"]["switch"][0]
        self.assertEqual(adaptive.follow(run, ["z35=" + rule["below"]])["next"], "z65")
        self.assertEqual(adaptive.follow(run, ["z35=17.35"])["next"], "z230")
        option = run.report["adaptive"]["policy"][1]["options"][0]
        self.assertTrue(adaptive.forbidden(option, ["z35"], {"z35": rule["below"]}))
        self.assertFalse(
            adaptive.forbidden(option, ["z35"], {"z35": F(rule["below"]) - F(1, 10**50)})
        )
        d["families"].pop("two_step")
        self.assertEqual(measure.experiment(d).report["adaptive"]["cost"], 2)

    def test_no_repeat_and_outside_menu(self):
        d = sample("tree")
        run = measure.experiment(d)
        for steps in (["root=1", "root=1"], ["absent=0"], ["root=1", "right=0", "rl=0", "rr=1"]):
            with self.assertRaises(ValueError):
                adaptive.follow(run, steps)

    def test_exact_critical_contact_is_failure(self):
        d = finite([[0, 0], [1, 1]], [1, 1], [1, 1])
        d["families"]["two_step"] = True
        r = measure.experiment(d).report
        self.assertEqual(r["status"], "OVERLAP")
        p = r["two_step"]["lower"]
        self.assertEqual(p["adaptive"]["p0"]["scale"], "1/2")
        self.assertEqual(p["fixed"]["p0 p1"], "1/2")
        for scale, cost in ((F(1, 2), None), (F(4999, 10000), 1)):
            t = measure.experiment(scaled(d, scale)).report
            self.assertEqual(t.get("adaptive", {}).get("cost"), cost)

    def test_zero_noise_and_limits(self):
        d = finite([[0, 1], [1, 0]], [1, 1], [0, 0])
        self.assertEqual(measure.experiment(d).report["adaptive"]["cost"], 1)
        for spec in (
            {"adaptive": 1},
            {"max_steps": 10},
            {"two_step": True},
            {"adaptive": True, "max_steps": 0},
        ):
            with self.assertRaises(ValueError):
                measure.experiment(d | {"families": spec})
        r = measure.experiment(
            sample("tree") | {"families": {"adaptive": True, "max_steps": 1}}
        ).report
        self.assertFalse(r["adaptive"]["optimal_cost"])
        self.assertEqual(r["adaptive"]["cost"], 7)
        self.assertIn("лимит", r["adaptive"]["reason"])

    def test_trusted_bounds_and_proofs(self):
        for name in ("sky", "spectrum"):
            run = measure.replay(REPORTS / f"{name}.json")
            self.assertEqual(
                run.certificate(), (ROOT / "examples/adaptive" / f"{name}.lean").read_text()
            )
            self.assertEqual(run.report["adaptive"]["cost_floor"], 3)
            p = run.report["two_step"]
            self.assertEqual(p["lower"]["adaptive"], p["upper"]["adaptive"])
            self.assertIn("∃ p f, Identifies s p f", run.certificate())

    def test_nonlinear_status(self):
        d = measure.load(ROOT / "examples/families/islands.toml")
        d["families"].update(adaptive=True, two_step=True)
        r = measure.experiment(d)
        self.assertEqual(r.report["adaptive"]["cost_floor"], 1)
        self.assertEqual(adaptive.follow(r, ["finish=0"])["survivors"], ["arch"])
        self.assertIn("reason", r.report["two_step"])

    def test_cli_follow_and_replay(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            src = REPORTS / "tree.json"
            path = Path(tmp) / "progress.json"
            step = ["--follow", str(src), "--json", str(path), "--read", "root=0"]
            self.assertEqual(measure.main(step), 0)
            self.assertEqual(json.loads(path.read_text())["next"], "left")
            self.assertEqual(measure.main([*step, "--read", "right=1"]), 1)
            r = json.loads(src.read_text())
            r["adaptive"]["policy"][0]["options"][0]["probe"] = "left"
            path.write_text(json.dumps(r))
            self.assertEqual(measure.main(["--follow", str(path)]), 1)
