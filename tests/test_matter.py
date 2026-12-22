"""Independent exact checks for material charges, positive modes and open intervals."""

import json
import tempfile
import unittest
from decimal import Decimal, localcontext
from itertools import product
from pathlib import Path
from random import Random

import sympy as sp

from physics_cas import exchange, falsify, matter
from physics_cas.bands import Band
from physics_cas.materials import atom, compile_materials, rounded
from physics_cas.strict import (
    Edge,
    Segment,
    StrictRegion,
    clip,
    expand,
    merge,
    subtract,
)
from research.matter_checks import (
    CASES,
    EXAMPLES,
    ROOT,
    experiment,
    optical,
    verify_modes,
)

REPORTS = ROOT / "reports/matter"


def segment(a, b, left=True, right=True):
    return Segment(
        Edge(None if a is None else sp.Rational(a), a is not None and left),
        Edge(None if b is None else sp.Rational(b), b is not None and right),
    )


def contains(parts, x):
    return any(
        (s.lower.value is None or x > s.lower.value or x == s.lower.value and s.lower.included)
        and (s.upper.value is None or x < s.upper.value or x == s.upper.value and s.upper.included)
        for s in parts
    )


def fixed(p, q, h):
    names = [f"x{i}" for i in range(len(h))]
    obs = {
        f"{s}{k}": {"source": s, "response": {k: "1"}, "band": [str(v), str(v)]}
        for s, point in [("a", p), ("b", q)]
        for k, v in zip(names, point, strict=True)
    }
    return {
        "channels": names,
        "observations": obs,
        "composition": {
            "a": dict.fromkeys(names, "0"),
            "b": dict(zip(names, map(str, h), strict=True)),
        },
    }


class StrictTests(unittest.TestCase):
    def test_zero_slack_and_empty_closure(self):
        r = StrictRegion(1, strict=[((1,), 0), ((-1,), 0)])
        self.assertIsNone(r.point)
        self.assertIn("zero_margin", r.report)
        r = StrictRegion(1, strict=[((1,), 0), ((-1,), -1)])
        self.assertIn("contradiction", r.report)

    def test_semi_open_and_unbounded(self):
        region = StrictRegion(2, cuts=[((1, 1), 1)], strict=[((0, -1), 0)])
        span, cert = region.project((1, 0))
        self.assertEqual(span, segment(None, 1, right=False))
        self.assertIn("zero_margin", cert["certificates"]["upper"]["face"])
        self.assertIn("ray", cert["certificates"]["lower"])
        both = StrictRegion(1).project((1,))[0]
        self.assertEqual(both, segment(None, None))
        r = StrictRegion(1, [Band((1,), -1, 3)], strict=[((-1,), 0)])
        self.assertEqual(r.project((1,))[0], segment(0, 3, left=False))

    def test_union_does_not_fill_missing_point(self):
        parts = [segment(None, 0, right=False), segment(0, None, left=False)]
        self.assertEqual(merge(parts), parts)
        self.assertEqual(merge([*parts, segment(0, 0)]), [segment(None, None)])
        self.assertEqual(subtract([segment(None, None)], parts), [segment(0, 0)])
        self.assertEqual(expand(parts, 1), [segment(None, None)])
        self.assertEqual(clip(parts, 0, 0), [])

    def test_boolean_operations(self):
        rng = Random(302)

        def generate():
            result = []
            for _ in range(3):
                lo, hi = sorted(rng.sample(range(-5, 6), 2))
                result.append(
                    segment(
                        lo if lo != -5 else None,
                        hi if hi != 5 else None,
                        bool(rng.randrange(2)),
                        bool(rng.randrange(2)),
                    )
                )
            return result

        for _ in range(75):
            a, b = generate(), generate()
            diff = subtract(a, b)
            clipped = clip(a, -2, 2)
            for j in range(-14, 15):
                x = sp.Rational(j, 2)
                self.assertEqual(contains(diff, x), contains(a, x) and not contains(b, x))
                self.assertEqual(contains(clipped, x), contains(a, x) and -2 <= x <= 2)

    def test_gap_inside_hole(self):
        small = [segment(0, 1), segment(5, 6)]
        large = [segment(0, 6)]
        self.assertEqual(falsify.distance(large, small), 2)
        self.assertEqual(falsify.distance([segment(None, None)], small), sp.oo)
        score, summary = falsify.evaluate(large, small, sp.S.One)
        self.assertEqual(score, 1)
        self.assertEqual(summary["robust_true"], [])
        score, summary = falsify.evaluate(
            large, [segment(0, 1, right=False), segment(5, 6, left=False)], sp.S.One
        )
        self.assertEqual(summary["robust_true"], [segment(3, 3).describe()])

    def test_window_does_not_clip_null(self):
        score, summary = falsify.evaluate([segment(0, 5)], [segment(0, 3)], sp.S.One, (4, 5))
        self.assertEqual(score, 1)
        self.assertEqual(summary["robust_true"], [])
        self.assertEqual(summary["readouts"], [segment(4, 6, left=False).describe()])


class MatterTests(unittest.TestCase):
    def test_examples_replay(self):
        for name in CASES:
            with self.subTest(example=name):
                run = exchange.replay(REPORTS / f"{name}.json")
                self.assertEqual(run.report["input"], experiment(name))
                self.assertEqual(run.certificate(), (EXAMPLES / f"{name}.lean").read_text())
                if "design" in run.report:
                    verify_modes(run.report)

    def test_tampering_endpoint(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = json.loads((REPORTS / "solar.json").read_text())
            end = data["forecasts"]["optical"]["composition"]["single"][0]["upper"]
            self.assertEqual(end, {"value": "186900000/706711", "included": False})
            end["included"] = True
            saved = Path(tmp) / "false.json"
            saved.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                exchange.replay(saved)

    def test_counterfactuals(self):
        for value, count in [(0, 0), (200, 1), (450, 2), (800, None)]:
            r = exchange.experiment(optical(value)).report
            self.assertTrue(r["shared"]["feasible"])
            self.assertEqual(r["composition"]["minimum"], count)

    def test_point_oracle(self):
        rng = Random(16)
        for dim in (1, 2, 3):
            for _ in range(25):
                p, q, h = [[rng.randint(-3, 3) for _ in range(dim)] for _ in range(3)]
                diff = sum(z * (b - a) for z, a, b in zip(h, p, q, strict=True))
                common = sum(z * x for z, x in zip(h, p, strict=True))
                if diff > 0 or (not diff and p == q and not common):
                    expected = sp.Matrix([p, q]).rank()
                else:
                    expected = None
                r = exchange.experiment(fixed(p, q, h)).report["composition"]
                self.assertEqual(r["minimum"], expected, (p, q, h))

    def test_equal_contrast(self):
        for p, q, h, count in [
            ([0, 1], [0, 1], [1, 0], 1),
            ([0, 1], [0, 2], [1, 0], None),
            ([1, 0], [1, 0], [1, 0], None),
            ([1, 0], [1, 0], [0, 0], 1),
            ([1, 0], [0, 0], [-1, 0], 1),
            ([0, 0], [1, 0], [1, 0], 1),
        ]:
            result = exchange.experiment(fixed(p, q, h)).report
            self.assertEqual(result["composition"]["minimum"], count)

    def test_generated_models_are_reconstructed(self):
        rng = Random(826)
        for _ in range(60):
            charges = {
                s: tuple(sp.Integer(rng.randint(-2, 2)) for _ in range(4)) for s in ("a", "b")
            }
            modes = [
                matter.Mode(
                    tuple(sp.Integer(rng.randint(-4, 4)) for _ in range(4)),
                    sp.Integer(rng.randint(-3, 3)),
                    sp.Integer(j),
                )
                for j in range(1, 6)
            ]
            points = {
                s: tuple(sum(col) for col in zip(*(m.signal(q) for m in modes), strict=True))
                for s, q in charges.items()
            }
            restored = matter.synthesize(charges, points)
            self.assertEqual(len(restored), sp.Matrix(list(points.values())).rank())
            self.assertTrue(all(m.denominator > 0 for m in restored))

    def test_exact_projections_against_fixed_observations(self):
        data = fixed([1, 2], [1, 1], [0, 1])
        data["observations"]["bx0"]["band"] = ["-2", "4"]
        data["observations"]["bx1"]["band"] = ["0", "3"]
        data["forecasts"] = {"target": {"source": "b", "response": {"x0": "1"}}}
        projected = exchange.experiment(data).report["forecasts"]["target"]["composition"]
        for j, kind in product(range(-12, 21), ("single", "any")):
            t = sp.Rational(j, 4)
            data["observations"]["extra"] = {
                "source": "b",
                "response": {"x0": "1"},
                "band": [str(t), str(t)],
            }
            r = exchange.experiment(data).report["composition"]["minimum"]
            self.assertEqual(
                contains(falsify._segments(projected[kind]), t),
                r is not None and (r <= 1 or kind == "any"),
            )

    def test_atom_with_decimal_oracle(self):
        with localcontext() as ctx:
            ctx.prec = 65
            for v, z in [("1", 1), ("4", 2), ("47.9", 22), ("195.1", 78)]:
                a = Decimal(v)
                t = z / a
                c = a ** (-Decimal(1) / 3)
                ref = {
                    "alpha": Decimal("0.00082") * t + Decimal("0.00077") * t * (z - 1) * c,
                    "q": -Decimal("0.036") * c
                    - Decimal("0.020") * (1 - 2 * t) ** 2
                    - Decimal("0.00014") * t * (z - 1) * c,
                }
                result = atom(sp.Rational(v), z)
                for key, val in ref.items():
                    got = result[key]
                    self.assertLessEqual(
                        abs(Decimal(int(got.p)) / int(got.q) - val), Decimal("5e-9")
                    )
                self.assertEqual(
                    11 * result["delta"] + 68 * result["electron"], sp.Rational(187, 10000)
                )
        self.assertEqual(rounded(sp.Rational(-1, 2 * 10**8), sp.S.Zero, sp.S.One), 0)

    def test_mixture_and_blind_shift(self):
        data = experiment("four")
        data["forecasts"] = {}
        data.pop("design")
        r = exchange.experiment(data).report
        self.assertEqual(
            r["invisible_shifts"], [{"axis": ["0", "0", "11", "68"], "universal": "-187/10000"}]
        )
        m = compile_materials(data["materials"], data["channels"])
        for i, j in zip(
            m["PtRh"],
            [9 * x / 10 + y / 10 for x, y in zip(m["Pt"], m["Rh"], strict=True)],
            strict=True,
        ):
            self.assertEqual(i, j)
        data["observations"]["electron_probe"] = {
            "source": "Earth",
            "clock": {"electron": "1"},
            "band": ["0", "1"],
        }
        self.assertFalse(exchange.experiment(data).report["invisible_shifts"])

    def test_design_incompatible_measurements(self):
        for value, status in [(450, "ALREADY_REJECTED"), (800, "NO_FIT")]:
            data = optical(value)
            data.update(
                forecasts={"probe": {"source": "Sun", "clock": {"alpha": "1"}}},
                design={"probe": "1"},
            )
            self.assertEqual(exchange.experiment(data).report["design"]["status"], status)

    def test_invalid_compositions(self):
        for data in [
            {"a": {"mix": {"b": "1"}}},
            {"a": {"mix": {"a": "1"}}},
            {"a": {"A": "1", "Z": "2"}},
            {"a": {"A": "1", "Z": "1"}, "b": {"mix": {"a": "0"}}},
        ]:
            with self.assertRaises(ValueError):
                compile_materials(data, ["q"])
        for key, value in [
            ("ratios", {}),
            ("models", {}),
            ("composition", {"Earth": "unknown"}),
            ("design", {"optical": "1"}),
            ("design", {"other": "2"}),
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                exchange.experiment(experiment("solar") | {key: value})
