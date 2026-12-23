import contextlib
import io
import json
import random
import tempfile
import unittest
from pathlib import Path

import sympy as sp

from physics_cas import atlas, causality, commands, polar, polar_lean, workflow
from physics_cas.atlas_completion import bound, omega
from physics_cas.atlas_lean import read as matrix
from physics_cas.causality_symbol import negative, pairing
from physics_cas.response_ball import Ball, design, initialize, residual
from research.atlas_checks import read as old
from research.polar_checks import LEAN, ROOT, classify, read

REPORTS = ROOT / "reports/polar"


def saved(key):
    return json.loads((REPORTS / f"{key}.json").read_text())


class Interpolation(unittest.TestCase):
    def test_rank_drop(self):
        old = Ball(sp.zeros(6), sp.eye(6))
        e = sp.eye(6)
        for y, count in ((e[:, 0], 2), (e[:, 1], 1), (e[:, 1] / 2, 2)):
            post, bad = old.observe(e[:, 0], y)
            self.assertIsNone(bad)
            self.assertEqual(post.pairs, count)
            self.assertEqual(post.center[:, 0], y)
            self.assertEqual(post.observe(e[:, 0], y), (post, None))
            self.assertEqual(post.observe(e[:, 3], omega(3) * y), (post, None))
            self.assertIsNone(post.observe(e[:, 0], y + e[:, 2] / 100)[0])

    def test_extremes_and_forecasts(self):
        rng = random.Random(183)
        for n in (2, 4, 6, 8):
            for _ in range(4):
                T = sp.Matrix(n, n, lambda i, j: rng.randint(-3, 3))
                D = T * T.T + sp.eye(n)
                ball, _ = initialize(D)
                C = ball.radius
                u, v = sp.eye(n)[:, 0], sp.eye(n)[:, 1]
                a, b = pairing(u, C), pairing(v, C)
                y = C * v * min(1, a / b)
                post, bad = ball.observe(u, ball.center * u + y)
                self.assertIsNone(bad)
                self.assertIsNone(negative(residual(C, [u]) - post.radius))
                for X in post.endpoints(v):
                    self.assertEqual(X * u, post.center * u)
                    self.assertIsNone(negative(D - X))
                    self.assertEqual(abs(pairing(v, X - post.center)), pairing(v, post.radius))
                self.assertIsNone(ball.observe(u, ball.center * u + 2 * C * u)[0])

    def test_kernel(self):
        e = sp.eye(4)
        C = sp.diag(1, 0, 1, 0)
        ball = Ball(sp.zeros(4), C)
        self.assertEqual(ball.endpoints(e[:, 1]), (sp.zeros(4),))
        self.assertIsNone(ball.observe(e[:, 0], e[:, 1] / 1000)[0])
        self.assertIsNone(ball.observe(e[:, 1], e[:, 0])[0])
        self.assertEqual(ball.observe(e[:, 1], sp.zeros(4, 1)), (ball, None))

    def test_order(self):
        e = sp.eye(6)
        ball = Ball(sp.zeros(6), e)
        u, v = e[:, 0], e[:, 1]
        a, b = ball.observe(u, v / 3)[0], ball.observe(v, u / 3)[0]
        self.assertEqual(a.observe(v, u / 3)[0], b.observe(u, v / 3)[0])
        self.assertIsNone(a.observe(v, -u / 3)[0])

    def test_separating_direction(self):
        data = polar.observe(saved("electric"), read("impossible"))
        self.assertEqual(data["status"], "conflict")
        w = sp.Matrix(list(map(sp.Rational, data["conflict"]["direction"])))
        C = matrix(data["prior"]["radius"])
        y = sp.Matrix([0, sp.Rational(9, 40), 0, sp.Rational(1, 100)])
        self.assertEqual(sp.Rational(9, 40) * pairing(w, C) - w.dot(y) ** 2, -1)

    def test_no_upper(self):
        item = polar.study({"upper": [["1", "0"], ["0", "-2"]]})
        self.assertEqual(item["status"], "excluded")
        self.assertLess(sp.Rational(item["conflict"]["value"]), 0)


class Plans(unittest.TestCase):
    def test_direct(self):
        plan = polar.study(read("direct"))["plan"]
        self.assertEqual(plan["menu"][1]["error"], ["1/3"] * 2)
        for bounds, val in zip(
            plan["free_error"], [2 + sp.sqrt(3), 2 - sp.sqrt(3), 0], strict=True
        ):
            lo, hi = map(sp.Rational, bounds)
            self.assertLessEqual(lo, val)
            self.assertLessEqual(val, hi)

    def test_restricted(self):
        initial = saved("four")
        self.assertEqual(initial["posterior"]["parameters"], 12)
        self.assertEqual(initial["next"], "e4")
        plan = polar.observe(initial, read("menu"))["plan"]
        self.assertEqual(plan["menu"][2]["probes"], ["left", "mid"])
        self.assertEqual(plan["menu"][2]["error"], ["624/6665"] * 2)
        self.assertEqual(plan["free_error"][2], ["39/760"] * 2)

    def test_center_adversary(self):
        report = saved("four")
        for k in range(3):
            item = report["predictions"][report["next"]]
            report = polar.observe(report, {"reply": item["mean"]})
            self.assertEqual(report["posterior"]["pairs"], 2 - k)
            self.assertEqual(
                report["plan"]["free_error"], saved("four")["plan"]["free_error"][k + 1 :]
            )
        self.assertEqual(report["status"], "identified")

    def test_blind(self):
        first = polar.observe(saved("electric"), {"menu": {"known": ["1", "0", "0", "0"]}})
        self.assertEqual(first["status"], "blind")
        self.assertNotIn("next", first)
        self.assertEqual(
            polar.observe(first, {"menu": {"mixed": ["1", "0", "0", "2"]}})["next"], "mixed"
        )

    def test_dependent(self):
        B = Ball(sp.zeros(4), sp.eye(4))
        menu = {k: sp.eye(4)[:, i] for i, k in ((0, "a"), (2, "c"))}
        p = design(B, menu)
        self.assertEqual(p["menu"][2]["probes"], ["a"])
        self.assertEqual(p["menu"][2]["remaining_pairs"], 1)

    def test_near_tie(self):
        c = 1 + sp.Rational(1, 10**30)
        B = Ball(sp.zeros(4), sp.diag(1, c, 1, c))
        p = design(B, {"a": sp.eye(4)[:, 0], "b": sp.eye(4)[:, 1]})
        self.assertEqual(p["menu"][1]["probes"], ["b"])
        self.assertEqual(p["menu"][1]["error"], ["1", "1"])


class Physics(unittest.TestCase):
    def test_noncommuting(self):
        x = sp.Matrix([1, 2, -1, 3])
        p = sp.Matrix([3, 1, 2, 1])
        R = sp.Matrix([[2, -1, 0, 2], [1, 0, -2, 1], [1, 1, 2, 3], [2, -1, 2, 0]])
        G = (R.T * R + sp.eye(4)) / 100
        run = bound(x, p, G)
        u, f = p[:2, :].col_join(-x[2:, :]), x[:2, :].col_join(p[2:, :])
        for cap in map(sp.Rational, run.polynomial()["largest"]):
            prior, _ = initialize(polar.ceiling(G, cap))
            ball = prior.observe(u, f)[0] if prior else None
            candidates = run.solve(cap)[1]
            self.assertEqual(bool(ball), bool(candidates))
            if ball:
                for X in ball.endpoints(sp.eye(4)[:, 0]):
                    A = polar.transverse(X)
                    self.assertEqual(A * x, p)
                    self.assertIsNone(negative(cap * A - G))
                for A in candidates:
                    W = A[:2, :2].inv()
                    V = W * A[:2, 2:]
                    X = W.row_join(V).col_join(V.row_join(-W))
                    self.assertIsNone(negative(ball.radius + ball.center - X))

    def test_existing_atlas(self):
        src = atlas.study(old("spectrum"))
        self.assertEqual(polar.from_atlas(src, {"point": "tight"})["status"], "identified")
        self.assertEqual(polar.from_atlas(src, {"point": "too_low"})["status"], "excluded")
        r = polar.from_atlas(src, {"point": "fixed"})
        self.assertEqual([e["projection"] for e in r["extremes"]], ["9/10", "10/9"])
        self.assertEqual(len({e["squared"] for e in r["extremes"]}), 1)

    def test_three_fields(self):
        parent = atlas.study(old("three"))
        r = polar.from_atlas(parent, {"point": "general"})
        self.assertEqual(r["posterior"]["pairs"], 2)
        self.assertEqual(r["plan"]["free_error"][0], r["plan"]["free_error"][1])

    def test_born(self):
        self.assertEqual(classify()["locus"], "u**2 + v**2 - 1")
        r = polar.replay(REPORTS / "electric.json")
        self.assertEqual(r["posterior"]["radius"][1][1], "9/40")
        self.assertEqual(
            saved("plus")["modes"]["tilt"]["determinant"],
            saved("minus")["modes"]["tilt"]["determinant"],
        )
        self.assertEqual(polar.simulate(r, saved("plus")), saved("low"))
        self.assertEqual(polar.simulate(r, saved("minus")), saved("high"))
        self.assertNotEqual(saved("low")["example"], saved("high")["example"])
        with self.assertRaises(ValueError):
            polar.simulate(saved("mixed"), saved("plus"))

    def test_root_guard(self):
        for val in ("-1", "0", "2", "1/d2*d2"):
            with self.subTest(val), self.assertRaises(ValueError):
                atlas.study(read("born") | {"add_sqrt": [val]})
            with self.subTest(val), self.assertRaises(ValueError):
                causality.study(read("plus") | {"subtract_sqrt": [val.replace("d2", "b1")]})
        with self.assertRaises(ValueError):
            atlas.study(read("born") | {"paths": {}})
        with self.assertRaises(ValueError):
            polar.study(
                {"atlas": {"fields": 1, "energy": ["0"], "add_sqrt": ["2"]}, "state": ["1", "0"]}
            )


class Integration(unittest.TestCase):
    def test_resume(self):
        src = ROOT / "examples/workflow/polar.toml"
        initial = workflow.run(src, through="electric")
        self.assertEqual(
            workflow.run(src, prior=initial),
            json.loads((ROOT / "reports/workflow/polar.json").read_text()),
        )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            target = Path(tmp) / "r.json"
            args = [
                "--resume",
                str(REPORTS / "electric.json"),
                "--read",
                str(ROOT / "examples/polar/answer.toml"),
                "--json",
                str(target),
            ]
            self.assertEqual(polar.main(args), 0)
            self.assertTrue(commands.replay_one(target)["ok"])
            self.assertEqual(polar.main(["--audit", str(target)]), 0)
            loaded = json.loads(target.read_text())
            self.assertEqual(loaded, saved("low"))
            loaded["posterior"]["pairs"] = 1
            with self.assertRaises(ValueError):
                polar.audit(loaded)

    def test_bad_requests(self):
        for change in (
            {"upper": [["1", "1"], ["0", "2"]]},
            {"menu": {}},
            {"cap": "1"},
            {"menu": {"x": ["0"] * 4}},
            {"readings": [{"drive": ["1"] * 4, "reply": ["0"]}]},
        ):
            with self.subTest(change), self.assertRaises(ValueError):
                polar.study(read("direct") | change)
        for change in ({"readings": []}, {"reply": ["0"] * 4, "readings": []}, {"unknown": {}}, {}):
            with self.subTest(change), self.assertRaises(ValueError):
                polar.observe(saved("electric"), change)

    def test_exports(self):
        for key in LEAN:
            self.assertEqual(
                polar_lean.certificate(saved(key)),
                (ROOT / f"examples/polar/{key}.lean").read_text(),
            )
