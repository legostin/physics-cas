import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from math import cos, pi, sin
from pathlib import Path
from random import Random

from physics_cas import commands, tone, tone_lean, workflow
from physics_cas.tone_circle import Cut, audit_envelope, direction, envelope
from physics_cas.tone_data import (
    Empty,
    Feasible,
    Series,
    parse_rows,
    reduce_series,
    trig,
)
from physics_cas.tone_data import test as affine
from physics_cas.tone_projection import absolute, project
from research.mirror_inputs import physics
from research.tone_checks import FLOW, LEAN
from research.tone_controls import check_losses, controls
from research.tone_figure import figure
from research.tone_inputs import ROOT, archived, local
from research.tone_proofs import loss_theorem
from research.tone_source import read, select

REPORT = ROOT / "reports/tone"


def saved(k):
    return json.loads((REPORT / f"{k}.json").read_text())


def grid():
    return [Cut(i, j, 1, 0) for i, j in [(1, 0), (0, 1), (-1, 0), (0, -1)]]


class CircleTests(unittest.TestCase):
    def test_rational_circle(self):
        for j in range(4):
            for n in range(33):
                a, b = Q(n, 32), Q(n + 1, 33)
                x, y, z = direction(j, a)
                self.assertEqual(x * x + y * y, z * z)
                self.assertEqual(direction(j, a, b), direction(j, b, a))
                self.assertEqual(
                    direction(j, Q(1)), tuple(2 * i for i in direction((j + 1) % 4, Q(0)))
                )

    def test_exact_square(self):
        for i in (1, 10, 25, 36):
            r = envelope(grid(), 1, i)
            audit_envelope(grid(), 1, r)
            a, b = map(Q, r["reciprocal"])
            self.assertLessEqual(2 * a * a, 1)
            self.assertGreaterEqual(2 * b * b, 1)
            self.assertLessEqual(b / a, 1 + Q(1, 2**i))
            self.assertEqual(a * Q(r["upper"]), 1)

    def test_early_stop_is_honest(self):
        obj = envelope(grid(), 1, limit=4)
        self.assertFalse(obj["converged"])
        self.assertIsNone(obj["upper"])
        audit_envelope(grid(), 1, obj)

    def test_cover_tampering(self):
        obj = envelope(grid(), 1)
        bad = deepcopy(obj)
        bad["cover"].pop()
        with self.assertRaises(ValueError):
            audit_envelope(grid(), 1, bad)
        obj["reciprocal"] = ["1", "1"]
        with self.assertRaises(ValueError):
            audit_envelope(grid(), 1, obj)

    def test_trig(self):
        for i in range(-145, 243):
            p = Q(i, 172)
            c, s, e = map(float, trig(p))
            x = 2 * pi * float(p)
            self.assertLessEqual(abs(c - cos(x)) + abs(s - sin(x)), e + 3e-15)
        self.assertEqual(trig(Q(-1, 4)), (0, -1, 0))

    def test_directional_minimum(self):
        # All sampled phases must obey the proven lower reciprocal.
        rng = Random(444)
        for _ in range(10):
            rows = grid() + [
                Cut(rng.randint(-7, 7), rng.randint(-7, 7), rng.randint(1, 4), rng.randint(0, 3))
                for _ in range(8)
            ]
            for sign in (-1, 1):
                r = envelope(rows, sign)
                audit_envelope(rows, sign, r)
                for k in range(73):
                    x = 2 * pi * k / 73
                    rho = max(
                        (row.c * cos(x) + row.s * sin(x) - sign * row.delta) / row.h for row in rows
                    )
                    self.assertLessEqual(float(Q(r["reciprocal"][0])), rho + 1e-12)


class SeriesTests(unittest.TestCase):
    def test_four_phases(self):
        r = tone.study(local()["toy"])
        self.assertLess(Q(r["inside"]) ** 2, 2)
        self.assertGreater(Q(r["upper"]) ** 2, 2)
        self.assertEqual(tone.observe(r, local()["low"])["status"], "inside")
        self.assertEqual(tone.observe(r, local()["high"])["status"], "refuted")
        self.assertEqual(tone.observe(r, {"amplitude": r["upper"]})["status"], "unresolved")
        self.assertEqual(tone.observe(r, {"amplitude": r["inside"]})["status"], "inside")

    def test_order_and_scale(self):
        spec = local()["toy"]
        spec["readings"].reverse()
        r = tone.study(spec | {"response": 3})
        self.assertEqual(3 * Q(r["inside"]), Q(saved("toy")["inside"]))
        self.assertEqual(3 * Q(r["upper"]), Q(saved("toy")["upper"]))
        c = tone.study({"period": 4, "cuts": r["cuts"], "precision": 16, "response": 3})
        self.assertEqual(c["outer"], r["outer"])
        self.assertEqual(c["inner"], r["inner"])

    def test_no_phase_coverage(self):
        for drift in [False, True]:
            r = tone.study(
                {
                    "period": 1,
                    "readings": [[0, 1, 1], [4, 1, 1]],
                    "drift": drift,
                    "amplitude": 10**8,
                }
            )
            self.assertIsNone(r["inside"])
            self.assertIsNone(r["upper"])
            self.assertEqual(r["status"], "inside")
            self.assertEqual(r["evidence"]["inner"]["units"], "per_amplitude")

    def test_exposure(self):
        r = tone.study(local()["toy"] | {"jitter": "1/8"})
        self.assertGreater(Q(r["upper"]), Q(saved("toy")["upper"]))
        self.assertLess(Q(r["inside"]), Q(saved("toy")["inside"]))
        q = tone.study(local()["toy"] | {"jitter": 2, "amplitude": 5})
        self.assertEqual(q["status"], "unresolved")

    def test_zero_must_be_strictly_accepted(self):
        for value in [2, 3]:
            with self.assertRaisesRegex(ValueError, "нулев"):
                tone.study({"period": 2, "readings": [[0, 0, 1], [1, value, 1]]})

    def test_drift_only(self):
        rows = [[i, 9 - 4 * i, 1] for i in range(12)]
        with self.assertRaises(ValueError):
            tone.study({"period": 4, "readings": rows})
        r = tone.study({"period": 4, "readings": rows, "drift": True})
        case = r["inner"]["witness"]
        fit = r["evidence"]["inner"]
        for t, y, d in rows:
            b = Q(fit["offset"]) + t * Q(fit["drift"])
            wave = (
                Q(case["amplitude"])
                * [Q(case["cos"]), Q(case["sin"]), -Q(case["cos"]), -Q(case["sin"])][t % 4]
            )
            self.assertLessEqual(abs(b + wave - y), d)

    def test_slope_certificates(self):
        rng = Random(12001)
        outcomes = set()
        for drift in [False, True]:
            for _ in range(150):
                n = rng.randint(2, 12)
                t = sorted(rng.randint(-3, 5) for _ in range(n))
                lo = [rng.randint(-3, 5) for _ in t]
                hi = [a + rng.randint(-1, 7) for a in lo]
                result = affine(t, lo, hi, drift)
                outcomes.add(type(result))
                if isinstance(result, Feasible):
                    for x, a, b in zip(t, lo, hi, strict=True):
                        v = result.intercept + x * result.slope
                        self.assertLessEqual(a, v)
                        self.assertLessEqual(v, b)
                else:
                    if drift:
                        self.assertEqual(sum(k * (t[i] - t[j]) for i, j, k in result.pairs), 0)
                    self.assertTrue(all(k > 0 for _, _, k in result.pairs))
                    self.assertLess(sum(k * (hi[i] - lo[j]) for i, j, k in result.pairs), 0)
        self.assertEqual(outcomes, {Empty, Feasible})

    def test_raw_against_sufficient_intervals(self):
        rng = Random(414)
        for drift in (False, True):
            for _ in range(10):
                rows = [[i + 8, rng.randint(-9, 9), 10, i + 7, i + 8] for i in range(13)]
                samples = parse_rows(rows, Q(22), Q("0.01"))
                s = Series(samples, drift)
                cuts, r, w = reduce_series(s, 12)
                for key, sign in [("outer", 1), ("inner", -1)]:
                    z = r[key]["witness"]
                    b, v = Q(w[key]["offset"]), Q(w[key]["drift"])
                    g = Q(r[key]["reciprocal"][1])
                    a = Q(z["amplitude"]) if g else 1
                    for t, y, d, c, u, e in samples:
                        delta = b + v * t + a * (c * Q(z["cos"]) + u * Q(z["sin"]))
                        self.assertLessEqual(
                            abs(delta - (y if g else 0)), (d if g else 0) + sign * e * a
                        )
                    audit_envelope(cuts, sign, r[key])

    def test_invalid_series(self):
        for fragment in (
            {"period": 0},
            {"period": False},
            {"precision": False},
            {"precision": 37},
            {"readings": [[1, 1, 1]]},
            {"drift": 1},
            {"readings": [[0, 1, 1], [1, 2, -1]]},
            {"readings": [[0, 1, 1], [1, 2, 1, 2, 3]]},
            {"cuts": []},
            {"jitter": -1},
            {"foo": 3},
            {"response": "0"},
            {"amplitude": "-1"},
        ):
            with self.assertRaises(ValueError):
                tone.study(local()["toy"] | fragment)
        for c in ([[0, 0, 0, 0]], [[1, 2, 3, -4]], [[1, 2, 3]], [[1, "1/7", 1, 0]]):
            with self.assertRaises(ValueError):
                tone.study({"period": 1, "cuts": c})


class ControlsTests(unittest.TestCase):
    def test_absolute(self):
        self.assertEqual(absolute([-2, 1]), (0, 2))
        self.assertEqual(absolute([-5, -4]), (4, 5))

    def test_projection_validation(self):
        p = physics() | {"select": ["p3_n4_n2_7_n4"]}
        field = local()["field"]
        for extra in [
            {"fractions": [1, 1]},
            {"fractions": [0]},
            {"fractions": ["1.2"]},
            {"fractions": []},
            {"leakage": [1, 2]},
            {"gain": -1},
            {"predict": "alpha"},
            {"predict": "bad"},
        ]:
            with self.assertRaises(ValueError):
                project(p, field | extra, Q(1), None, None)
        with self.assertRaises(ValueError):
            project(p | {"opened": {}}, field, Q(1), None, None)

    def test_zero_in_box(self):
        p = physics() | {"select": ["p3_n4_n2_7_n4"]}
        r = project(p, local()["field"], Q(400), Q(0), Q(0))
        self.assertEqual(r["box"]["response"], "0")
        self.assertIsNone(r["box"]["fraction_upper"])
        self.assertEqual(r["nominal"]["response"], "7/300")
        self.assertEqual(r["fractions"]["1"]["box"]["gap"], 1)
        self.assertEqual(r["fractions"]["1"]["nominal"]["rejected"], 1)

    def test_matching_parameters_shared(self):
        p = physics() | {"select": ["p3_n4_n2_7_n4"]}
        # Both observables have exactly opposite variations in z. The
        # linear combination stays constant at leakage weight one.
        p["slopes"] = {"alpha": "color", "qcd": "0"}
        p["parameters"] = {
            "z": {"range": ["-1/4", "1/4"], "slopes": {"alpha": "color", "qcd": "-color"}}
        }
        r = project(p, local()["field"] | {"leakage": [0, 1]}, Q(400), None, None)
        self.assertEqual(r["box"]["response"], "1")
        self.assertEqual(r["fractions"]["1"]["box"]["inside"], 1)

    def test_study_controls(self):
        r = json.loads((ROOT / "reports/workflow/tone.json").read_text())["results"]
        c = controls(r)
        self.assertEqual(c, saved("controls"))
        self.assertEqual(figure(r, c), (REPORT / "limits.svg").read_text())
        self.assertEqual(c["rejected_nominal_box"]["omission"]["1"], [2046, 2043])
        self.assertEqual(c["rejected_nominal_box"]["f400"]["1/100"], [0, 0])
        self.assertEqual(c["rejected_nominal_box"]["loose"]["1/10"], [0, 0])

    def test_bad_support(self):
        r = json.loads((ROOT / "reports/workflow/tone.json").read_text())["results"]
        info = saved("source")
        for m in info["leave_one_out"]["cover"].values():
            for data in m["dependencies"].values():
                data.append(1)
        with self.assertRaises(ValueError):
            check_losses(r, info)

    def test_source_policy(self):
        # Missing, reversed and wide gates must not silently be repaired.
        rows = [
            (0, None, None, 0, 1, 1),
            (3, 4, 2, 0, 1, 1),
            (6, 4, 6, 0, 1, 1),
            (8, 8, 9, 0, 1, 1),
        ]
        self.assertEqual(len(select(rows)), 2)
        self.assertEqual(len(select(rows, swap=True)), 3)
        self.assertEqual(select(rows, short=True, point=True), [[8, 0, 3, 8, 8]])
        with self.assertRaisesRegex(ValueError, "сумма"):
            read(FLOW)

    def test_workflow(self):
        result = workflow.run(FLOW)
        self.assertEqual(result, json.loads((ROOT / "reports/workflow/tone.json").read_text()))
        self.assertEqual(len(archived()), 23)
        with self.assertRaises(ValueError):
            workflow.submit(
                {"join": ["line400", "models"], "via": "tone", "data": local()["field"]},
                result["results"],
            )
        with self.assertRaises(ValueError):
            tone.join(result["results"]["models"], result["results"]["trial"], local()["field"])

    def test_replay(self):
        self.assertTrue(commands.replay_one(REPORT / "f400.json")["ok"])
        bad = saved("line400")
        bad["outer"]["cover"][0][1] = "1/2"
        with self.assertRaises(ValueError):
            tone.audit(bad)
        bad = saved("toy")
        bad["evidence"]["inner"]["offset"] = "6"
        with self.assertRaises(ValueError):
            tone_lean.certificate(bad)

    def test_lean_sources(self):
        for k in LEAN:
            src = tone_lean.certificate(saved(k))
            self.assertEqual(src, (ROOT / f"examples/tone/{k}.lean").read_text())
            self.assertIn("rcases ToneLaw.circle", src)
            self.assertIn("∀ A x y : ℝ", src)
            self.assertNotIn("sorry", src)

    def test_robust_certificate(self):
        r = json.loads((ROOT / "reports/workflow/tone.json").read_text())["results"]
        src = loss_theorem(r)
        self.assertEqual(src, (ROOT / "examples/tone/robust.lean").read_text())
        self.assertIn("∀ (bad : ℕ)", src)
        self.assertIn("rcases available", src)
        self.assertNotIn("sorry", src)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as text:
            out = Path(d) / "q.json"
            proof = Path(d) / "q.lean"
            f = ROOT / "examples/tone"
            self.assertEqual(tone.main([str(f / "toy.toml"), "--json", str(out)]), 0)
            self.assertEqual(tone.main(["--audit", str(out)]), 0)
            self.assertEqual(tone.main(["--replay", str(out), "--emit", str(proof)]), 0)
            self.assertEqual(proof.read_text(), (f / "toy.lean").read_text())
            self.assertEqual(tone.main(["--resume", str(out), "--read", str(f / "high.toml")]), 0)
            self.assertIn("refuted", text.getvalue())
