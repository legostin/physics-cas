import io
import json
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, lab, radiative, radiative_lean, workflow
from physics_cas.casimir_bounds import direction, unpack
from physics_cas.casimir_phases import orient
from physics_cas.casimir_profiles import (
    Block,
    active,
    bilinear,
    cyclic,
    harmonics,
    powers,
)
from physics_cas.radiative_matrix import FIELD, GAP, adapted, project, zero_test
from physics_cas.radiative_orbits import (
    candidates,
    designs,
    frames,
    offset,
    orientations,
    waves,
)
from physics_cas.radiative_phases import basis, classify, det, phase_model
from physics_cas.radiative_series import coefficients
from physics_cas.shield_fourier import Group
from physics_cas.vacuum_series import Box
from research.radiative_audit import cosets
from research.radiative_checks import PROOFS, validate
from research.radiative_figure import figure
from research.radiative_inputs import EX, FLOW, FOUR, OUT, ROOT, TEN, THREE, demo

G = Group(10, 1, 4)
X = Box(Q(0), Q(1, 40000))


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def selected(code):
    return next(candidates(G, 10, 2, code))[1]


class Geometry(unittest.TestCase):
    def test_orthogonal_pairs(self):
        for w in range(1, 6):
            expected = {
                ((x, y), (u, v))
                for x, y, u, v in product(
                    range(1, w + 1), range(w + 1), range(-w, 1), range(1, w + 1)
                )
                if x * u + y * v == 0
            }
            z = list(map(waves, frames(w)))
            self.assertEqual(set(z), expected)
            self.assertEqual(len(z), len(expected))

    def test_wave_metric(self):
        for d, b in candidates(G, 10, 2, None):
            self.assertEqual(len(d["waves"]), 2)
            total = [Q(0)] * 3
            for t in b[1:]:
                self.assertEqual(8 * t.b, 10 * t.a)
                for x, y, _, _, c in t.terms:
                    for i, v in enumerate((x * x, x * y, y * y)):
                        total[i] += t.a * t.group.order * c * c * v / 2
            self.assertEqual(total, [1, 0, 1])

    def test_orders(self):
        self.assertEqual(len(list(designs(G, 7, 2))), 1)
        rows = list(candidates(G, 10, 2, None))
        self.assertEqual(
            Counter(sum(b.group.order for b in bl) for _, bl in rows), {15: 4, 18: 4, 19: 8, 20: 48}
        )

    def test_offsets(self):
        for _, h in designs(G, 10, 2):
            g = Group(*h, 0) if isinstance(h, tuple) else h
            all_flips = []
            for (s, t), flips in orientations(h):
                x, y = offset(h, (s, t))
                self.assertEqual((g.a * x) % 1, Q(1 - s, 4))
                self.assertEqual((g.b * y - g.k * x) % 1, Q(1 - t, 4))
                all_flips += flips
            self.assertCountEqual(all_flips, product((1, -1), repeat=2))

    def test_extra_classes(self):
        z = saved("negative")
        self.assertEqual(len([t for t in z["rows"] if not t["sign_flips"]]), 22)
        self.assertEqual(cosets(z), 16)

    def test_offsets_are_verified(self):
        t = selected(FOUR)[2]
        self.assertEqual(t.shift, (0, Q(1, 10)))
        self.assertEqual(Block.parse(t.record(), X.hi), t)
        for v in ([0, "1/11"], [0, 1], [0], ["-1/5", 0], False):
            with self.assertRaises(ValueError):
                Block.parse(t.record() | {"shift": v}, X.hi)

    def test_even_ring_half_step(self):
        _, b, _ = selected(FOUR)
        c = replace(b, shift=(Q(1, 8), Q(0)))
        flipped = replace(b, terms=tuple((*t, -z) for *t, z in b.terms))
        self.assertEqual(powers(b, 8), powers(flipped, 8))
        for i, (a, f) in enumerate(zip(powers(b, 7), powers(c, 7), strict=True)):
            self.assertEqual(a[1], -f[1])
            if i == 3:
                self.assertNotEqual(a[1], 0)


class Projections(unittest.TestCase):
    def test_guard_of_rank_one(self):
        self.assertEqual(adapted(selected(THREE)), FIELD)
        self.assertEqual(saved("tilt")["rows"][0]["basis"], [[4, -1], [1, 4]])

    def test_newton(self):
        for code in (TEN, THREE, FOUR):
            b = selected(code)
            self.assertTrue(zero_test(b, (1, 1, -1, 1)))
            self.assertFalse(zero_test(b, (1, 1)))
            for t in b:
                self.assertTrue(all(v[1] == v[3] for v in powers(t, 28)))
        self.assertFalse(zero_test((active(Group(12, 1, 2)),), (1, 1, -1, 1)))

    def test_bilinear(self):
        for x in product(range(-2, 3), repeat=3):
            self.assertEqual(bilinear(GAP, *x), bilinear(FIELD[0], *x) - bilinear(FIELD[1], *x))
            self.assertEqual(bilinear((1, 1, -1, 1), *x), x[2] - x[0])

    def test_mixed_away_from_symmetry(self):
        t = selected(TEN)
        self.assertFalse(zero_test((t[0], cyclic(10, 5, 2, 1, 2)), (1, 1, -1, 1)))

    def test_vacuum_projection(self):
        z = [{"order": k, "curvature": [str(v), str(v)]} for k, v in ((2, 17), (3, -3), (4, 5))]
        s = Box(Q(1, 2), Q(1, 2))
        for vector in ((3, 7), (-3, 1, 5, 8), GAP):
            row = project(z, vector, s)
            a, b = vector[:2]
            c, d = vector[-2:]
            f = (
                Q((a + b) * (c + d) * 17, 16)
                - Q((b * d - a * c) * 6, 32)
                + Q((b - a) * (d - c) * 5, 64)
            )
            self.assertEqual(unpack(row["curvature"]).lo / 2 ** row["order"], f)

    def test_series_matches_direction(self):
        for code in (THREE, TEN, FOUR):
            b = selected(code)
            co = coefficients(b, X, 8, 48)
            for dr in ((1, 1), (-1, 1), (1, 1, -1, 1)):
                z = direction(b, X, 48, 5, dr)
                for j in range(z["order"], min(8, z["last"]) + 1):
                    a, c = dr[:2]
                    d, e = dr[-2:]
                    t = Box(Q(0), Q(0))
                    for (k, u, v), w in co.items():
                        if k == j:
                            t += w.scale(-(a * u + c * v) * (d * u + e * v))
                    h = unpack(z["coefficients"][str(j)])
                    self.assertLessEqual(max(t.lo, h.lo), min(t.hi, h.hi))

    def test_original_flip(self):
        b = selected(TEN)
        old = orient((active(G), cyclic(10, 10, 1, 1, 4)), (1, -1))
        self.assertEqual(powers(b[1], 12), powers(old[1], 12))

    def test_spectrum_inversion(self):
        for b in selected(THREE):
            for row in harmonics(b, 9):
                coeff = {(i, j): c for i, j, c in row}
                for (i, j), v in coeff.items():
                    self.assertEqual(coeff[-i, -j], v)


class Phases(unittest.TestCase):
    def test_basis(self):
        for _, h in designs(G, 10, 2):
            g = Group(*h, 0) if isinstance(h, tuple) else h
            p, q = basis(g, 7)
            self.assertEqual(abs(det(p, q)), g.order)
            self.assertTrue(g.survives(p) and g.survives(q))
        self.assertIsNone(basis(Group(9, 10, 0), 7))

    def test_active_fixed(self):
        z = phase_model(selected(TEN))
        self.assertTrue(all(not (i or j) for rows in harmonics(z[0], 12) for i, j, _ in rows))
        self.assertEqual(z[1].shift, (0, 0))

    def test_transverse_cluster(self):
        c = classify(selected(TEN), X, 96, 5)
        self.assertTrue(c["complete"])
        self.assertEqual(len(c["heads"]), 4)
        left, right = map(unpack, c["signs"])
        self.assertLess(right.hi, 0)
        self.assertLessEqual(left.lo, 4 * right.hi)
        self.assertGreaterEqual(left.hi, 4 * right.lo)
        self.assertGreater(Q(c["errors"][1][0]), Q(c["strength"][1]))

    def test_insufficient(self):
        self.assertFalse(classify(selected(FOUR), X, 96, 0)["complete"])
        self.assertIsNone(saved("coarse")["minimum"])

    def test_not_all_phases_after_pick(self):
        self.assertFalse(saved("three")["all_phases"])
        self.assertIsNone(saved("four")["minimum"])
        self.assertTrue(saved("few")["all_phases"])

    def test_several_scales(self):
        fits = lambda k: {tuple(z["id"]) for z in saved(k)["rows"] if z["verdict"] == "passes"}
        self.assertLess(fits("edge"), fits("findscan0"))
        self.assertEqual(fits("wide"), fits("edge"))
        self.assertEqual(len(fits("edge")), 5)


class Integration(unittest.TestCase):
    def test_invalid_constraints(self):
        for v in (
            {"winding": False},
            {"pick": [1, 1, 2, 2, 4, 7, 1, 1]},
            {"extra": 70},
            {"weight": [0, 1]},
            {"weight": [-1, 0]},
            {"sign": False},
            {"depth": 9},
            {"cut": 16},
            {"scale": [0, 0]},
            {"scale": [0, 1]},
            {"unknown": 5},
            {"pick": None},
        ):
            with self.assertRaises(ValueError, msg=str(v)):
                radiative.study(demo() | v)

    def test_no_shapes(self):
        z = demo() | {"extra": 5, "winding": 1}
        del z["pick"]
        t = radiative.study(z)
        self.assertEqual(t["status"], "empty")
        self.assertFalse(t["all_phases"])

    def test_honest_no_clock(self):
        z = radiative.study(demo())
        self.assertEqual(z["rows"][0]["verdict"], "stable")
        self.assertIsNone(z["demand"])
        self.assertIsNone(z["background"])

    def test_nested_source(self):
        with self.assertRaises(ValueError):
            radiative.generate(saved("demo"), {})
        with self.assertRaises(ValueError):
            radiative.observe(saved("demo"), {"source": demo()["source"]})
        with self.assertRaises(ValueError):
            radiative.study(demo() | {"source": demo()["source"] | {"mass": "volume"}})

    def test_corruption(self):
        for f in (
            lambda z: z.update(all_phases=True),
            lambda z: z["rows"].clear(),
            lambda z: z["rows"][0]["blocks"][-1].pop("shift"),
            lambda z: z["stationary"][0].update(complete=False),
        ):
            z = saved("demo")
            f(z)
            with self.assertRaises(ValueError):
                radiative.audit(z)
            with self.assertRaises(ValueError):
                radiative_lean.certificate(z)

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/radiative.json").read_text())
        results = z["results"]
        data = validate(results)
        self.assertEqual(data, saved("controls"))
        self.assertEqual(sum(len(x) for x in data["samples"].values()), 84)
        svg = figure(results, data)
        ElementTree.fromstring(svg)
        self.assertEqual(svg, (OUT / "selection.svg").read_text())
        for key in PROOFS:
            self.assertEqual(results[key], saved(key))

    def test_certificates(self):
        for k in PROOFS:
            p = radiative_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            p = Path(d) / "r.json"
            t = Path(d) / "p.lean"
            self.assertEqual(
                radiative.main([str(EX / "demo.toml"), "--json", str(p), "--emit", str(t)]), 0
            )
            self.assertIn("окружностей 19", stream.getvalue())
            self.assertEqual(t.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(radiative.main(["--audit", str(p)]), 0)
            self.assertEqual(
                radiative.main(
                    ["--resume", str(OUT / "wide.json"), "--read", str(EX / "three.toml")]
                ),
                0,
            )
