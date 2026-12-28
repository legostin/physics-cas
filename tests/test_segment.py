import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch

from physics_cas import commands, lab, segment, segment_lean, workflow
from physics_cas.contrast import dot
from physics_cas.dual_scale import minimize
from physics_cas.evolve_model import Box, point
from physics_cas.mixing_wave import Wave
from physics_cas.segment_design import domain, opening, slots
from physics_cas.segment_family import family
from physics_cas.segment_signal import Arc, contrast, minimum, readings
from research.segment_checks import KEYS, PROOFS, validate
from research.segment_figure import figure
from research.segment_inputs import EX, FLOW, OUT, ROOT, load


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


class SegmentFamily(unittest.TestCase):
    def test_disjoint_endpoint_guard(self):
        s = load("toy")
        s["source"]["initial"]["p"] = [2, 0]
        s["source"]["initial"]["q"] = [0, 0]
        s["range"] = [0, 1]
        s["line"] = {"p": [-2, 0], "q": [0, 1]}
        # The componentwise majorant here is (2,1), not a real member.
        # Its failure must never be reported as an exclusion.
        r = segment.study(s)
        self.assertEqual(r["guard"]["energy"]["status"], "outside")
        self.assertEqual(r["status"], "unresolved")

    def test_shifted_initial(self):
        s = load("toy")
        s["line"] = {"p": [1, -1], "q": [0, "1/3"], "drift": 1, "offset": -2}
        s["range"] = ["-1/3", "1/4"]
        a, b = map(Wave.load, segment.study(s)["endpoints"])
        self.assertEqual(a.p, (Q("2/3"), Q("1/3")))
        self.assertEqual(b.q, (0, Q("13/12")))
        self.assertEqual((a.offset, b.drift), (Q(2, 3), Q(1, 4)))

    def test_bad_family(self):
        for edit in (
            {"range": [1, 0]},
            {"range": [0]},
            {"horizon": 3},
            {"line": {"slow": 2}},
            {"line": {"p": [0]}},
            {"padding": "0"},
            {"attempt": 0},
        ):
            with self.assertRaises(ValueError):
                segment.study(load("toy") | edit)
        with self.assertRaises(ValueError):
            segment.join({"a": saved("loose"), "b": saved("toy")}, load("demo"))

    def test_reset(self):
        z = segment.study(saved("light")["input"])
        z["channels"]["E3_Cs"]["ends"][0]["gate"] = "7"
        with self.assertRaises(ValueError):
            segment.audit(z)

    def test_degenerate(self):
        r = segment.study(load("toy") | {"range": [0, 0]})
        f = family(r)
        self.assertEqual(f.waves[0], f.waves[1])
        self.assertEqual(f.chord_error, 0)

    def test_inherited_channels(self):
        for k in ("main", "light", "mirror", "heavy"):
            r = saved(k)
            self.assertEqual(r["status"], "covered")
            self.assertTrue(all(t["passed"] for t in r["channels"].values()))
        raw = saved("main")["input"]
        raw["source"]["channels"]["E3_E2"]["gate"] = 1
        self.assertEqual(segment.study(raw)["status"], "unresolved")

    def test_signed_crossing(self):
        z = saved("sign")["plan"]["triple"]
        self.assertTrue(z["clock"]["common"])
        self.assertFalse(z["fall"]["common"])
        a, b = z["fall"]["families"].values()
        self.assertGreater(Q(a["range"][0]), 0)
        self.assertLess(Q(b["range"][1]), 0)


class Quadratic(unittest.TestCase):
    def test_minima(self):
        for a, b, c in product(range(-4, 5), repeat=3):
            m, t = minimum(a, b, c)
            self.assertTrue(0 <= t <= 1)
            self.assertEqual(a + b * t + c * t * (1 - t), m)
            self.assertTrue(
                all(a + b * s + c * s * (1 - s) >= m for s in [Q(j, 20) for j in range(21)])
            )
        self.assertEqual(minimum(1, 1, -3), (Q(2, 3), Q(1, 3)))

    def test_arithmetic(self):
        a = Arc(Box(-1, 2), Box(-3, 4), Box(-5, 6))
        b = Arc(Box(0, 2), Box(-1, 0), Box(2, 3))
        v = contrast([a, b], {0: Q(-2), 1: Q(3)})
        q, (i, j) = v.extrema()
        for t in [Q(x, 50) for x in range(51)] + [i, j]:
            x = v.at(t)
            self.assertEqual(x, a.at(t).scale(-2) + b.at(t).scale(3))
            self.assertTrue(q.lo <= x.lo <= x.hi <= q.hi)
        self.assertEqual(v.at(i).lo, q.lo)
        self.assertEqual(v.at(j).hi, q.hi)

    def test_exact_quadrature(self):
        s = load("toy")
        s["source"]["initial"]["q"] = [1, 0]
        s["line"] = {"p": ["1/3", 0], "q": ["-1/4", 0]}
        r = segment.study(s)
        a = readings(r, {"kind": "clock", "radius": 0}, [0])[0]
        for t in [Q(j, 40) for j in range(41)]:
            x = 2 * t - 1
            target = (1 + x / 3) * (1 - x / 4)
            self.assertTrue(a.at(t).lo <= target <= a.at(t).hi)

    def test_tangents(self):
        for n in (1, 2, 5, 50):
            for u in (Q(0), Q(1), Q(2, 3), Q(1, 9)):
                a, b = u, 1 - u
                self.assertTrue(all(dot(c, (a, a * b, b, a * b)) >= y for c, y in domain(n)))
        with self.assertRaises(ValueError):
            domain(0)

    def test_hard_inequality(self):
        v = minimize([((), (1,), 1, 4)], 0, domain=[((-1,), -1)])
        self.assertEqual((v.scale, v.weights), (3, (1,)))
        self.assertEqual(v.prices, {0: Q(1), 1: Q(1)})
        with self.assertRaises(ValueError):
            minimize([((), (1,), 1, 4)], 0, domain=[((1,), 1)])

    def test_upper_and_lower_for_constant_sets(self):
        from physics_cas.segment_design import Slot, optimum, summarize

        rng = Random(85)
        for _ in range(36):
            a, b, c, d = sorted(rng.sample(range(-50, 50), 4))
            f = Arc(point(Q(a)), point(Q(b)), point(Q(0)))
            g = Arc(point(Q(c)), point(Q(d)), point(Q(0)))
            data = [Slot("k", Q(2), (), Q(3), f, g)]
            v = summarize(data, ["a", "b"], optimum(data, 4))
            self.assertEqual(list(map(Q, v["halfwidth"])), [Q(c - b, 6)] * 2)


class Design(unittest.TestCase):
    def test_clock_alias(self):
        for k in ("twins", "first"):
            z = saved(k)
            self.assertEqual(z["status"], "alias")
            self.assertEqual(z["plan"]["halfwidth"], ["0", "0"])
            l, h = map(Q, z["plan"]["triple"]["clock"]["common"])
            self.assertLess(l, -7)
            self.assertGreater(h, -5)
        with self.assertRaises(ValueError):
            segment.observe(saved("first"), {"measurements": []})

    def test_calibration(self):
        for k in ("demo", "year", "later", "drift", "joint", "gravity"):
            z = saved(k)
            p = z["plan"]
            w = p["observations"]
            for tag, ins in z["input"]["calendar"]["instruments"].items():
                sub = [(Q(v["weight"]), Q(v["time"])) for v in w if v["instrument"] == tag]
                if ins["background"] != "zero":
                    self.assertEqual(sum(x for x, _ in sub), 0)
                if ins["background"] == "line":
                    self.assertEqual(sum(x * t for x, t in sub), 0)
            lo, hi = map(Q, p["halfwidth"])
            self.assertTrue(0 < lo <= hi)
            self.assertEqual(Q(p["cost"]), 1)

    def test_invalid_instruments(self):
        a, b = saved("toy"), saved("other")
        for change in (
            {"background": "unknown"},
            {"radius": -1},
            {"weight": 0},
            {"kind": "gravity"},
            {"kind": "clock", "charges": []},
        ):
            c = load("demo")
            c["instruments"]["clock"].update(change)
            with self.assertRaises(ValueError):
                slots(a, b, c)
        for change in (
            {"first": 0},
            {"step": 0},
            {"count": True},
            {"count": 9000},
            {"times": []},
            {"resolution": 0},
            {"instruments": {}},
        ):
            with self.assertRaises(ValueError):
                slots(a, b, load("demo") | change)

    def test_pair_upper_witness(self):
        z = saved("year")
        v = z["plan"]
        a, b = [saved(k) for k in v["labels"]]
        data = slots(a, b, z["input"]["calendar"])
        u, t = map(Q, v["witness_pair"]["at"])
        shift = list(map(Q, v["linear"]["background"]))
        hi = Q(v["halfwidth"][1])
        for row in data:
            delta = row.at(u, t)
            d = dot(shift, row.columns)
            self.assertLessEqual(max(abs(delta.lo - d), abs(delta.hi - d)), 2 * hi * row.cost)

    def test_open(self):
        z = saved("demo")
        plan = z["plan"]
        d = plan["observations"]
        for j, k in enumerate(plan["labels"]):
            predictions = []
            for r in d:
                x, y = map(Q, r[("left", "right")[j]][0])
                value = (x + y) / 2 + Q(r["time"]) * 3 + 60
                predictions.append([r["instrument"], r["time"], str(value), "1/10"])
            r = segment.observe(z, {"measurements": predictions})
            self.assertEqual(r["plan"], plan)
            self.assertEqual(r["opening"]["consistent"], [k])
            self.assertEqual(segment.audit(r), r)
            with self.assertRaises(ValueError):
                segment.observe(r, {"measurements": predictions})
            for sample in (predictions[::-1], predictions[1:]):
                with self.assertRaises(ValueError):
                    opening(plan, sample)
            predictions[0][-1] = -1
            with self.assertRaises(ValueError):
                opening(plan, predictions)
        rows = [[r["instrument"], r["time"], 0, 0] for r in d]
        self.assertEqual(segment.observe(z, {"measurements": rows})["status"], "refuted")

    def test_no_optimizer(self):
        with patch("physics_cas.segment_design.minimize", side_effect=AssertionError):
            self.assertEqual(segment.audit(saved("joint")), saved("joint"))

    def test_bad_prices(self):
        for key, x in (
            ("scale", "0"),
            ("background", []),
            ("prices", {}),
            ("lift", ["0", "1", "0", "1"]),
        ):
            z = saved("year")
            z["plan"]["linear"][key] = x
            with self.assertRaises(ValueError):
                segment.audit(z)

    def test_mutations(self):
        for key, attr in (
            ("main", "endpoints"),
            ("loose", "guard"),
            ("year", "contrast"),
            ("first", "triple"),
            ("joint", "observations"),
            ("sign", "halfwidth"),
        ):
            r = saved(key)
            r.get("plan", r)[attr] = None
            with self.assertRaises(ValueError):
                segment_lean.certificate(r)


class Publication(unittest.TestCase):
    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/segment.json").read_text())
        results = flow["results"]
        for k in KEYS:
            self.assertEqual(saved(k), results[k])
        z = validate(results)
        self.assertEqual(z, saved("controls"))
        self.assertEqual(figure(z), (OUT / "design.svg").read_text())

    def test_proofs(self):
        for k in PROOFS:
            p = segment_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("decide +kernel", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            q = Path(d) / "test.json"
            p = Path(d) / "proof.lean"
            self.assertEqual(
                segment.main([str(EX / "toy.toml"), "--json", str(q), "--emit", str(p)]), 0
            )
            self.assertEqual(p.read_text(), (EX / "toy.lean").read_text())
            self.assertEqual(json.loads(q.read_text()), saved("toy"))
            self.assertEqual(segment.main(["--audit", str(q)]), 0)
            self.assertEqual(segment.main(["--replay", str(OUT / "demo.json")]), 0)
