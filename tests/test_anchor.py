import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import prod
from pathlib import Path
from random import Random

from physics_cas import anchor, anchor_lean, beat_plan, commands, workflow
from physics_cas.anchor_geometry import spectators
from physics_cas.anchor_speed import Rate, analyze, best, rates, retain, tolerate
from physics_cas.binary_forms import (
    PRECISION,
    Matrix,
    compile_forms,
    corners,
    enclose,
    spectrum,
)
from physics_cas.budget_fit import observations
from research.anchor_checks import PROOFS, validate
from research.anchor_controls import all_positive, controls, inverse
from research.anchor_figure import figure
from research.anchor_forecast import evaluate, forecast
from research.anchor_inputs import FLOW, ROOT, archived, local, mixture
from research.anchor_source import extract, verify_clock
from research.inputs_toml import section

REPORT = ROOT / "reports/anchor"


def saved(name):
    return json.loads((REPORT / f"{name}.json").read_text())


def last(r):
    return r["test"]["levels"][-1]["tests"][-1]


class SpectralTest(unittest.TestCase):
    def test_roots(self):
        self.assertEqual(enclose(1, 2, 1), (PRECISION, PRECISION))
        self.assertEqual(enclose(10, 2, 1), (PRECISION, PRECISION))
        self.assertEqual(enclose(-6, -1, 1), (-3 * PRECISION, 2 * PRECISION))
        self.assertEqual(enclose(0, -7, 2), (-7 * PRECISION // 2, 0))

    def test_eigenvector(self):
        for a, b, d in product(range(-3, 4), repeat=3):
            m = Matrix(a, b, d, 3)
            x, y = m.witness()
            low, _ = enclose(a * d - b * b, 3 * (a + d), 9)
            val = m.value(x, y)
            self.assertTrue(0 <= val - Q(low, PRECISION) <= Q(1, 10**11))
            if a * d < b * b:
                self.assertLess(val, 0)

    def test_temporarily_negative(self):
        # Both corner matrices are positive multiples of I.
        # Their common scalar dips below zero between them.
        terms = [
            (1, [(-1, 0), (2, 0)], [(-2, 0), (1, 0)]),
            (1, [(0, -1), (0, 2)], [(0, -2), (0, 1)]),
        ]
        a, b, m = spectrum(1, terms)
        self.assertTrue(a <= -Q(1, 4) < b)
        self.assertTrue(all(t.value(1, 1) == 2 for t in m))

    def test_multilinear(self):
        rng = Random(75107)
        for n in range(4):

            def vec(n=n):
                return [
                    tuple(Q(rng.randint(-8, 8), rng.randint(1, 9)) for _ in range(2))
                    for _ in corners(n)
                ]

            for _ in range(4):
                rows = [(rng.randint(-2, 4), vec(), vec()) for _ in range(3)]
                low, high, vertices = spectrum(n, rows)
                self.assertTrue(low <= high)

                def direct(w, x, y, rows=rows):
                    def linear(p):
                        return sum((a * x + b * y) * t for t, (a, b) in zip(w, p, strict=True))

                    return sum(k * linear(u) * linear(v) for k, u, v in rows) / (x * x + y * y)

                for j, m in enumerate(vertices):
                    weights = [int(j == k) for k in range(2**n)]
                    self.assertEqual(m.value(2, 3), direct(weights, 2, 3))
                for i in range(25):
                    params = [Q(rng.randint(0, 10), 10) for _ in range(n)]
                    w = [prod(z) for z in product(*[(1 - u, u) for u in params])]
                    t = direct(w, rng.randint(-20, 20), rng.randint(1, 15))
                    self.assertTrue(low <= t <= high)

    def test_no_carries(self):
        for n in range(4):
            self.assertEqual(len({sum(t) for t in product(corners(n), repeat=4)}), 5**n)
        with self.assertRaises(ValueError):
            compile_forms(2, [])
        with self.assertRaises(ValueError):
            corners(4)
        with self.assertRaises(ValueError):
            compile_forms(1, [(1, [(1, 1)], [(1, 1)])])

    def test_independent_basis(self):
        A = inverse()
        constant = [7] * 125
        self.assertTrue(all_positive(constant, A))
        self.assertFalse(all_positive([-1] * 125, A))
        self.assertFalse(all_positive([(i % 5 - 2) ** 2 for i in range(125)], A))

    def test_multiple_axes(self):
        self.assertEqual(len(spectators(3)), 14)
        self.assertIn((0, 0, 0), spectators(3))
        for v in product(range(-1, 2), repeat=3):
            self.assertTrue(v in spectators(3) or tuple(-x for x in v) in spectators(3))
        data = [anchor.study(mixture(n))["generator"] for n in (0, 4, 140, 141)]
        self.assertEqual([t["status"] for t in data], ["positive"] * 3 + ["counterexample"])
        self.assertTrue(Q(data[2]["lower"]) > 0 > Q(data[3]["sample"]))
        self.assertEqual(Q(data[1]["lower"]), Q("0.042468578601"))
        for k in ("lower", "upper"):
            seq = [Q(v[k]) for v in data]
            self.assertEqual(seq, sorted(seq, reverse=k == "lower"))


class SpeedTest(unittest.TestCase):
    def test_negative_gaps(self):
        self.assertEqual(Rate(0, 1, Q(-2), Q(1), Q(2)).value, -2)
        self.assertEqual(Rate(0, 1, Q(2), Q(1), Q(2)).value, 1)
        read = [[3, 14, 1, 2, 4], [0, 4, 1], [6, 16, 1]]
        self.assertEqual(Q(analyze({"readings": read})["levels"][0]["lower"]), 0)
        self.assertEqual(
            Q(analyze({"readings": read, "multiplier": 0})["levels"][0]["lower"]), Q(3, 4)
        )

    def test_erasure_summary_every_pair(self):
        rng = Random(753)
        for n in range(4, 13):
            read = [
                [i * 3, rng.randrange(-9, 9), 1, i * 3, i * 3 + rng.choice([1, 2, 4])]
                for i in range(n)
            ]
            original = rates(observations(read, Q(1), Q(1, 4)))
            slim = [retain(c, 2) for c in original]
            for seq in slim:
                self.assertLessEqual(len(seq), 7)
            for q in range(3):
                both = []
                for indices in combinations(range(n), q):
                    a = best(original, indices)
                    self.assertEqual(a, best(slim, indices))
                    both.append(a[0])
                full = tolerate(original, q)
                self.assertEqual(tolerate(slim, q), full)
                self.assertEqual(Q(full["lower"]), min(both))

    def test_summary_zero_witness(self):
        # Retaining only the best unmasked witness would falsely
        # implicate rows 9 and 33 as well.
        cfg = archived()["spare"]["clock"]
        r = analyze(cfg)
        self.assertEqual(r["levels"][1]["removed"], [11])
        s = [list(map(Rate.load, cfg["rates"][k])) for k in ("plus", "minus")]
        self.assertEqual([i for i in range(94) if not best(s, (i,))[0]], [11])

    def test_free_linear_part(self):
        r = {"readings": [[t, 5 + t * t, 1] for t in range(9)], "losses": 2}
        a = analyze(r)
        for t, row in enumerate(r["readings"]):
            row[1] += 43 - 12 * t
        b = analyze(r)
        self.assertEqual([l["lower"] for l in a["levels"]], [l["lower"] for l in b["levels"]])

    def test_all_windows_overlap(self):
        x = {"readings": [[i, i * i, 1, 0, 5] for i in range(5)], "multiplier": 0}
        self.assertEqual(analyze(x)["levels"][0]["lower"], "0")

    def test_rebuild_small_source(self):
        data = [list(map(Q, (i, 7 * i * i + 2, 1, i, i))) for i in range(10)]
        m, s = extract(data, Q(2))
        self.assertEqual(s["rows"], 10)
        self.assertEqual(analyze(m | {"losses": 2})["levels"][2]["lower"], s["checks"][2]["lower"])
        self.assertLess(verify_clock(data)["passed"], 10)

    def test_invalid(self):
        for s in [
            {},
            {"readings": [[0, 1, 0]] * 3},
            {"rates": {"plus": [[1, 1, 1, 1, 2]], "minus": []}, "span": [1, 5]},
            {"rates": {"plus": [[2, 3, 1, 1, 6]], "minus": []}, "span": [1, 5]},
            {"rates": {"plus": [[1, 2, 1, 0, 2]], "minus": []}, "span": [1, 5]},
            {"rates": {"plus": [], "minus": []}, "span": [1, 5], "multiplier": 1},
            local()["toy"]["clock"] | {"span": [0, 2]},
            local()["toy"]["clock"] | {"losses": 3},
        ]:
            with self.subTest(s=s), self.assertRaises(ValueError):
                analyze(s)


class EnergyTest(unittest.TestCase):
    def test_degenerate(self):
        self.assertEqual(anchor.minimum(Q(0), Q(0), Q(0)), 0)
        self.assertIsNone(anchor.minimum(Q(1), Q(0), Q(0)))
        self.assertEqual(anchor.minimum(Q(3), Q(4), Q(0)), Q(9, 4))
        self.assertEqual(anchor.minimum(Q(3), Q(0), Q(4)), Q(3, 4))
        self.assertEqual(anchor.minimum(Q(6), Q(1), Q(1)), 4)
        self.assertFalse(anchor.strong(Q(6), Q(1), Q(1), Q(4)))

    def test_outward_rounding(self):
        rng = Random(7654)
        for _ in range(70):
            a, b, d = (Q(rng.randrange(1, 10**4), rng.randrange(1, 10**4)) for _ in range(3))
            lower = anchor.minimum(a, b, d)
            self.assertTrue(a - d * lower >= 0 and (a - d * lower) ** 2 >= b * lower)
            self.assertFalse(anchor.strong(a, b, d, lower + Q(1, 10**16)))

    def test_wider_support_weaker_bound(self):
        hit = local()["hit"]
        start = anchor.study(local()["toy"])
        vals = []
        for h, v in [(0, 1), (1, 1), (1, 2), (2, 2), (2, 100)]:
            obs = {"segments": {"a": [1 - h, 1 + h, 1]}, "energy": hit["energy"] | {"variation": v}}
            vals.append(Q(last(anchor.observe(start, obs))["energy_lower"]))
        self.assertTrue(all(a > b for a, b in pairwise(vals)))

    def test_one_lost_anchor(self):
        toy = local()["toy"]
        hit = {"segments": {k: [1, 1, m] for k, m in zip("abc", (1, 2, 5), strict=True)}}
        for i in range(3):
            r = anchor.study(toy | hit | {"energy": {"unit": 1, "fraction": "4/5", "losses": i}})
            self.assertEqual(last(r)["support"], list("abc"[: i + 1]))
            self.assertEqual(last(r)["status"], "refuted" if i == 0 else "unresolved")

    def test_lower_frequency(self):
        m = local()
        r = anchor.study(m["toy"] | m["hit"] | {"energy": {"unit": 1, "fraction": 3, "floor": 1}})
        self.assertFalse(last(r)["anchor_reject"])
        self.assertEqual(last(r)["status"], "refuted")
        self.assertEqual(last(r)["energy_lower"], "4")

    def test_zero_response(self):
        toy = local()["toy"]
        toy["law"]["norm"] = 0
        out = anchor.study(toy | local()["hit"])
        self.assertIsNone(last(out)["energy_lower"])
        self.assertEqual(out["status"], "refuted")
        self.assertIn("AnchorLaw.limited", anchor_lean.certificate(out))

    def test_boundary(self):
        record = local()["toy"] | local()["hit"]
        record["energy"]["fraction"] = 1
        self.assertEqual(anchor.study(record)["status"], "unresolved")

    def test_unknown_sign(self):
        r = anchor.study(mixture(141) | archived()["standard"])
        self.assertEqual(r["test"]["reason"], "no_positive_bound")
        self.assertEqual(r["status"], "unresolved")

    def test_bad_models(self):
        m = local()["toy"] | local()["hit"]
        for patch in (
            {"energy": {}},
            {"segments": {}},
            {"law": {"lower": 1, "upper": 0, "norm": 2}},
            {"segments": {"a": [2, 0, 1]}},
            {"segments": {"a": [0, 1, -1]}},
            {"dormant": 0},
            {"unknown": 1},
            {"geometry": {}},
            *[
                {"energy": m["energy"] | p}
                for p in (
                    {"unit": 0},
                    {"losses": 1},
                    {"fraction": -1},
                    {"variation": "9/10"},
                    {"floor": -1},
                )
            ],
        ):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                anchor.study(m | patch)
        for p in (
            {"dormant": False},
            {"pair": "missing"},
            {"dormant": -1},
            {"pair": []},
            {"geometry": mixture()["geometry"] | {"source": ["Sun", "Earth"]}},
        ):
            with self.subTest(p=p), self.assertRaises(ValueError):
                anchor.study(mixture() | p)
        s = mixture()
        s["geometry"]["slopes"]["alpha"] = "+volume"
        with self.assertRaises(ValueError):
            anchor.study(s)


class PlanTest(unittest.TestCase):
    def test_schedule(self):
        p = forecast()
        self.assertEqual(p, saved("forecast"))
        self.assertEqual(p["plan"]["candidates"], 21870)
        self.assertEqual(p["plan"]["spacing"], 65)
        self.assertTrue(Q("3.82") < Q(p["plan"]["halfwidth_limit"]) < Q("3.83"))

    def test_open(self):
        r = saved("forecast")
        example = {"times": r["plan"]["times"], "errors": [3, 3, 3], "label": r["label"]}
        for y, expected in [(0, ["affine"]), (15, ["long"]), (-15, ["decade"]), (100, [])]:
            event = example | {"readings": [70, 100 + y, 130]}
            self.assertEqual(evaluate(r, event)["consistent"], expected)
            event["readings"] = [0, y, 0]
            self.assertEqual(evaluate(r, event)["consistent"], expected)
        event = example | {"readings": [0, 0, 0], "errors": [10, 10, 10]}
        self.assertEqual(evaluate(r, event)["consistent"], r["models"])
        for x in (
            {"times": [0, 1, 2]},
            {"errors": [0, -1, 0]},
            {"readings": [0, 0]},
            {"label": "relative"},
            {"extra": []},
            {"errors": [False] * 3},
        ):
            with self.assertRaises(ValueError):
                evaluate(r, event | x)

    def test_forced_overlap(self):
        signals = saved("forecast")["inputs"]
        p = beat_plan.schedule([signals[1]] * 2, 0, 3, 1, 0)
        self.assertEqual(p["status"], "overlap")
        self.assertEqual(p["halfwidth_limit"], "0")
        with self.assertRaises(ValueError):
            beat_plan.schedule(signals, 0, 3, 1, "0.6")
        with self.assertRaises(ValueError):
            beat_plan.schedule(signals, 0, 2, 1, "0.2")


class Reports(unittest.TestCase):
    def test_archive(self):
        p = archived()
        r = workflow.run(FLOW)["results"]
        self.assertEqual(
            r, json.loads((ROOT / "reports/workflow/anchor.json").read_text())["results"]
        )
        for name, d in r.items():
            if name != "families":
                self.assertEqual(d, saved(name))
        data = saved("source")
        validate(r, data)
        c = controls(p, r, data)
        self.assertEqual(c, saved("controls"))
        self.assertEqual(c["independent"]["signs"], 86000)
        self.assertEqual(figure(r, c, saved("forecast")), (REPORT / "transfer.svg").read_text())

    def test_proofs(self):
        for k in PROOFS:
            text = (ROOT / f"examples/anchor/{k}.lean").read_text()
            self.assertEqual(anchor_lean.certificate(saved(k)), text)
            self.assertNotIn("sorry", text)

    def test_mutations(self):
        for k in ("standard", "tight", "escape"):
            raw = saved(k)
            a = deepcopy(raw)
            a["generator"]["lower"] = "0"
            with self.assertRaises(ValueError):
                anchor.audit(a)
            if k != "escape":
                v = last(raw)
                v["support"].clear()
                with self.assertRaises(ValueError):
                    anchor_lean.certificate(raw)

    def test_actions(self):
        p = archived()
        r = anchor.study(mixture(4))
        self.assertEqual(r, saved("survey"))
        first = anchor.observe(r, {"clock": p["standard"]["clock"]})
        data = {k: v for k, v in p["standard"].items() if k != "clock"}
        self.assertEqual(anchor.observe(first, data), saved("standard"))
        with self.assertRaises(ValueError):
            anchor.observe(first, p["standard"])
        with self.assertRaises(ValueError):
            anchor.observe(saved("standard"), data)
        with self.assertRaises(ValueError):
            anchor.generate(saved("survey"), {})
        with self.assertRaises(ValueError):
            anchor.generate(
                json.loads((ROOT / "reports/reciprocity/survey.json").read_text()),
                {"source": "Mars", "pair": "TA6V_PtRh"},
            )

    def test_cli(self):
        self.assertIs(commands.engine("anchor"), anchor)
        result = commands.replay_one(REPORT / "standard.json")
        self.assertTrue(result["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            path = Path(d)
            for a in ("toy", "hit"):
                (path / f"{a}.toml").write_text(section(local()[a]))
            data = path / "toy.json"
            output = path / "hit.lean"
            self.assertEqual(anchor.main([str(path / "toy.toml"), "--json", str(data)]), 0)
            self.assertEqual(
                anchor.main(
                    ["--resume", str(data), "--read", str(path / "hit.toml"), "--emit", str(output)]
                ),
                0,
            )
            self.assertEqual(output.read_text(), (ROOT / "examples/anchor/hit.lean").read_text())
            self.assertEqual(anchor.main(["--audit", str(data)]), 0)
            self.assertEqual(anchor.main(["--replay", str(data)]), 0)
            with self.assertRaises(ValueError):
                anchor.replay(REPORT / "controls.json")
