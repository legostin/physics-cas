import io
import json
import math
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from physics_cas import commands, holdout, holdout_lean, holdout_shape, workflow
from physics_cas.holdout_rows import Problem, Reading, assess, fixed
from physics_cas.holdout_wave import Band, Scale, Wave, cover
from research.holdout_checks import PROOFS, validate
from research.holdout_figure import figure
from research.holdout_inputs import FLOW, ROOT, archived, frozen, observations, toy
from research.holdout_source import entries, root, sources
from research.inputs_toml import section

REPORT = ROOT / "reports/holdout"


def saved(name):
    return json.loads((REPORT / f"{name}.json").read_text())


def problem(rows):
    return Problem.load(
        toy()["toy"] | {"series": {"sample": {f"g{i}": r for i, r in enumerate(rows)}}}
    )


def exact_feasible(gates):
    # Brute force breakpoints of every affine comparison. Complements
    # of open intervals are closed, so this includes isolated slopes.
    slopes = {Q(0)}
    for i, j in product(gates, repeat=2):
        slopes.update((a - b) / (s - t) for s, a in i.lower for t, b in j.upper if s != t)
    return any(
        max(g.limits(b)[0] for g in gates) <= min(g.limits(b)[1] for g in gates) for b in slopes
    )


class Windows(unittest.TestCase):
    def test_frozen(self):
        m = frozen()
        for k in ("long", "decade"):
            v = m["models"][k]
            w = Wave.load(v)
            for t in (Q(0), Q(60666), Q(123, 7), Q(-8581, 2)):
                x = t - w.reference
                z = w.point(t)
                y = float(w.offset + w.drift * x) + (
                    float(w.cosine) * math.cos(2 * math.pi * float(x / w.period))
                    + float(w.sine) * math.sin(2 * math.pi * float(x / w.period))
                ) * math.cos(2 * math.pi * float((x - w.center) / w.slow))
                self.assertLessEqual(float(z.low) - 1e-10, y)
                self.assertLessEqual(y, float(z.high) + 1e-10)

    def test_phase(self):
        w = Wave.load(toy()["toy"]["models"]["pulse"])
        self.assertEqual([w.point(Q(i)).low for i in (0, 2, 4, 6, 8)], [4, 0, -4, 0, 4])
        self.assertTrue(w.point(Q(8 * 10**40)).contains(w.point(Q(0))))

    def test_center_extremum(self):
        w = Wave.load(toy()["toy"]["models"]["pulse"])
        r = cover(w, -1, 1)
        self.assertGreater(r.cells, 1)
        self.assertEqual(r.at_b.low, 4)
        self.assertTrue(r.outer.contains(Band(0, 4)))
        self.assertLess(r.outer.high - 4, Q(1, 10**5))

    def test_limit(self):
        w = Wave.load(toy()["toy"]["models"]["pulse"])
        r = cover(w, -1, 1, limit=1)
        self.assertGreater(r.outer.high, 4)
        self.assertEqual(r.at_a, r.at_b)
        with self.assertRaises(ValueError):
            cover(w, 2, 1)

    def test_constant(self):
        w = Wave.load({"reference": 1, "offset": 3, "drift": -4})
        self.assertEqual(cover(w, 0, 1).outer, Band(3, 7))
        self.assertEqual(cover(w, 3, 3).outer, Band(-5, -5))

    def test_rounding(self):
        p = problem([[0, 0, 5, 2, 1]])
        r = assess(p.models["flat"], p, p.series["sample"])
        self.assertEqual(r["required"], ["2", "2"])
        self.assertEqual(r["rows"]["g0"]["levels"]["1"]["gap"], "2")
        self.assertEqual(r["levels"]["2"]["status"], "possible")

    def test_exposure(self):
        p = problem([[-1, 1, 1, 1]])
        t = fixed(p.models["pulse"], p.scale, p.series["sample"]["g0"], [0], p.tolerance)
        self.assertEqual(t["required"], ["0", "0"])

    def test_inverse(self):
        s = Scale(Q(2), Q(1, 4))
        a = Band(Q(-4), Q(8))
        z = s.convert(a, inverse=True)
        self.assertEqual(z, Band(-1, 2))
        self.assertEqual(s.convert(z, inverse=True, back=True), a)
        with self.assertRaises(ValueError):
            s.convert(a.expand(4), inverse=True)

    def test_inverse_k(self):
        w = Wave.load({"reference": 0, "offset": 0, "drift": 1})
        r = fixed(w, Scale(Q(2), Q(1, 4)), Reading.load([0, 8, -2, 1, 0, True]), [0, 1], Q(0))
        self.assertEqual(r["native"], ["-1", "0"])
        self.assertEqual(r["required"], ["1", "1"])
        self.assertEqual(r["levels"]["1"]["status"], "possible")

    def test_invalid(self):
        for row in (
            [0, 0, 1, True],
            [0, 0, 1, 0],
            [1, 0, 0, 1],
            [0, 1, 5, 1, -1],
            [0, 0, 1, 1, 0, 2],
            [0, 0, 1, 1, 0, True],
        ):
            with self.assertRaises(ValueError):
                problem([row])
        for k, v in (
            ("levels", [1, 2, 1]),
            ("levels", [-1, 2]),
            ("primary", 5),
            ("series", {}),
            ("scale", {}),
            ("models", {}),
            ("tolerance", 0),
            ("other", 0),
            ("levels", [True]),
        ):
            with self.assertRaises(ValueError):
                Problem.load(frozen() | {k: v})
        a = frozen()["models"]["long"]
        for k, v in (("slow", 0), ("period", -1), ("other", 10)):
            with self.assertRaises(ValueError):
                Wave.load(a | {k: v})


class Slopes(unittest.TestCase):
    def test_insufficient(self):
        for sample in ([[0, 0, 1, 1], [1, 2, 2, 1]], [[0, 2, 0, 1], [1, 3, 1, 1], [3, 5, 3, 1]]):
            p = problem(sample)
            self.assertEqual(
                holdout_shape.assess(p.models["flat"], p, p.series["sample"])["status"],
                "insufficient",
            )

    def test_open_boundaries(self):
        gates = [
            holdout_shape.Gate(str(i), ((Q(i), Q(3 * i + 1)),), ((Q(i), Q(3 * i + 1)),))
            for i in range(4)
        ]
        s = holdout_shape.solve(gates)
        self.assertEqual((s["drift"], s["offset"]), ("3", "1"))
        self.assertEqual(holdout_shape.solve(gates, limit=1)["status"], "unresolved")

    def test_same_time(self):
        p = problem([[0, 0, 4, 1], [0, 0, -4, 1], [1, 1, 3, 1], [2, 2, 5, 1]])
        r = holdout_shape.assess(p.models["flat"], p, p.series["sample"])
        self.assertEqual(r["status"], "refuted")
        self.assertIn([None, None], [step[2:] for step in r["levels"]["1"]["forbidden"]])

    def test_breakpoints(self):
        rng = Random(278)
        for i in range(80):
            gates = []
            for n in range(4):
                s, t = sorted(Q(rng.randrange(-3, 5)) for _ in range(2))
                a, b = Q(rng.randrange(-7, 8)), Q(rng.randrange(-7, 8))
                w = Q(rng.randrange(4))
                gates.append(holdout_shape.Gate(str(n), ((s, a), (t, b)), ((s, a + w), (t, b + w))))
            result = holdout_shape.solve(gates)
            self.assertEqual(result["status"] == "possible", exact_feasible(gates))
            if result["status"] == "possible":
                m, d = Q(result["offset"]), Q(result["drift"])
                self.assertTrue(all(g.limits(d)[0] <= m <= g.limits(d)[1] for g in gates))

    def test_generated(self):
        rng = Random(420)
        for _ in range(12):
            a, b = rng.randrange(-30, 30), rng.randrange(-4, 5)
            windows = [
                [i, i + 1, a + b * i + (4 if i % 8 == 0 else -4), "0.01"] for i in range(0, 21, 4)
            ]
            p = problem(windows)
            r = holdout_shape.assess(p.models["pulse"], p, p.series["sample"])
            self.assertEqual(r["status"], "possible")
            info = assess(p.models["pulse"], p, p.series["sample"])
            limits = info["levels"]["1"]["calibration"]["necessary_drift"]
            self.assertLessEqual(Q(limits["lower"]), b)
            self.assertGreaterEqual(Q(limits["upper"]), b)

    def test_refinement(self):
        p = problem([[0, 0, 4, "0.001"], [3, 5, -4, "0.001"], [8, 8, 4, "0.001"]])
        f = lambda d: holdout_shape.assess(p.models["pulse"], p, p.series["sample"], depth=d)[
            "status"
        ]
        self.assertEqual(f(0), "unresolved")
        self.assertEqual(f(1), "possible")

    def test_correction(self):
        v = holdout.study(frozen() | observations()["ptb"])
        for k in ("long", "decade"):
            r = v["models"][k]["series"]["PTB_E3_Sr4"]["full"]["levels"]
            c = r["2"]["calibration"]
            self.assertEqual(c["binding"], ["C0", "C3"])
            self.assertGreater(Q(c["gap"]), 9)
            self.assertEqual(r["3"]["calibration"]["status"], "possible")
            self.assertLess(Q(c["necessary_drift"]["upper"]), Q(1, 10))


class Transfer(unittest.TestCase):
    def test_prohibits_refit(self):
        r = holdout.study(frozen())
        self.assertEqual(r["status"], "forecast")
        for k in ("models", "levels", "primary", "scale", "tolerance", "extra"):
            with self.assertRaises(ValueError):
                holdout.observe(r, toy()["drift"] | {k: 5})
        hit = holdout.observe(r, observations()["ptb"])
        self.assertEqual(r["rules_sha256"], hit["rules_sha256"])
        with self.assertRaises(ValueError):
            holdout.observe(hit, observations()["network"])

    def test_toy(self):
        t = toy()
        forecast = holdout.study(t["toy"])
        dr = holdout.observe(forecast, t["drift"])
        self.assertEqual(dr["status"], "refuted")
        bad = holdout.observe(forecast, t["fault"])
        for m in ("flat", "pulse"):
            self.assertEqual(
                dr["models"][m]["series"]["sensor"]["shape"]["status"],
                "possible" if m == "pulse" else "refuted",
            )
            self.assertEqual(bad["models"][m]["series"]["sensor"]["shape"]["status"], "refuted")

    def test_mixed(self):
        rules = {
            "models": {"line": {"reference": 0, "offset": 0, "drift": 1}},
            "scale": {"base": 2, "unit": "1/4"},
            "levels": [1],
            "primary": 1,
        }
        table = {
            "mix": {
                "a": [0, 0, 0, "0.01"],
                "b": [4, 4, 4, "0.01"],
                "c": [8, 8, -1, "0.01", 0, True],
            }
        }
        r = holdout.study(rules | {"series": table})
        self.assertEqual(r["status"], "possible")
        self.assertEqual(r["models"]["line"]["series"]["mix"]["shape"]["status"], "possible")

    def test_no_overstatement(self):
        # A high curvature enclosure for a late unresolved extremum.
        w = Wave.load(toy()["toy"]["models"]["pulse"])
        r = fixed(w, Scale(Q(1), Q(1)), Reading.load([0, 1000000, 10, 1]), [1], Q(1))
        self.assertEqual(r["levels"]["1"]["status"], "unresolved")

    def test_round_out(self):
        for x in (Q(0), Q(4), Q(1, 19), Q(981541, 776), Q(1, 10**25)):
            self.assertLessEqual(x, root(x) ** 2)
            self.assertLessEqual(root(x) - Q(1, 10**6), math.sqrt(x))

    def test_data(self):
        self.assertEqual(len(entries()), 20)
        self.assertEqual(len(sources()), 8)
        self.assertEqual(
            {k: sum(len(v) for v in archived()[k]["series"].values()) for k in ("daily", "faults")},
            {"daily": 68, "faults": 91},
        )
        self.assertEqual(entries()["rocitEight"][2], 659)
        self.assertEqual(entries()["alternative"][2], 664)

    def test_results(self):
        flow = workflow.run(FLOW)
        self.assertEqual(flow, json.loads((ROOT / "reports/workflow/holdout.json").read_text()))
        rows = flow["results"]
        for label, r in rows.items():
            self.assertEqual(saved(label), r)
        self.assertEqual(validate(rows), saved("controls"))
        self.assertEqual(figure(rows["ptb"]), (REPORT / "comparison.svg").read_text())
        self.assertEqual(rows["means"]["models"]["constant"]["status"], "refuted")
        self.assertEqual(rows["network"]["models"]["constant"]["status"], "possible")

    def test_tampering(self):
        original = saved("ptb")
        for what in ("rules_sha256", "status", "full", "input", "shape"):
            r = deepcopy(original)
            if what in ("shape", "full"):
                r["models"]["long"]["series"]["PTB_E3_Sr4"][what]["status"] = "invalid"
            elif what == "input":
                r[what]["models"]["long"]["slow"] = 40000
            else:
                r[what] = "wrong"
            with self.assertRaises(ValueError):
                holdout.audit(r)

    def test_certificates(self):
        for name in PROOFS:
            src = holdout_lean.certificate(saved(name))
            self.assertEqual(src, (ROOT / f"examples/holdout/{name}.lean").read_text())
        body = (ROOT / "examples/holdout/ptb.lean").read_text()
        for s in ["exact HoldoutLaw.miss", "exact HoldoutLaw.noShift", "exact HoldoutLaw.inside"]:
            self.assertIn(s, body)

    def test_cli(self):
        self.assertIs(commands.engine("holdout"), holdout)
        self.assertTrue(commands.replay_one(REPORT / "ptb.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            folder = Path(d)
            for k in ("toy", "drift"):
                (folder / (k + ".toml")).write_text(section(toy()[k]))
            out = folder / "toy.json"
            lean = folder / "test.lean"
            self.assertEqual(holdout.main([str(folder / "toy.toml"), "--json", str(out)]), 0)
            self.assertEqual(
                holdout.main(
                    [
                        "--resume",
                        str(out),
                        "--read",
                        str(folder / "drift.toml"),
                        "--emit",
                        str(lean),
                    ]
                ),
                0,
            )
            self.assertEqual(lean.read_text(), (ROOT / "examples/holdout/drift.lean").read_text())
            self.assertEqual(holdout.main(["--audit", str(out)]), 0)
            self.assertEqual(holdout.main(["--replay", str(out)]), 0)
