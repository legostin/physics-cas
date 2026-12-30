import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import accumulate, product
from math import atan, pi
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, lab, poles, poles_lean, workflow
from physics_cas.casimir_shells import shells
from physics_cas.poles_exact import MAXCUT, ball, exact, pairs, shell
from physics_cas.poles_lattice import Grid, annulus, channels, counts, outside, volumes
from physics_cas.poles_modes import (
    Search,
    area,
    best,
    channel_set,
    onset,
    response,
    velocity,
    whole,
)
from physics_cas.vacuum_series import Box
from research.poles_audit import exact_counts, jacobi, tensor
from research.poles_checks import PROOFS, validate
from research.poles_figure import figure
from research.poles_inputs import EX, FLOW, OUT, ROOT, demo, geometry, inputs, load


def saved(key):
    return json.loads((OUT / f"{key}.json").read_text())


class Lattice(unittest.TestCase):
    def test_theta(self):
        for n in range(21):
            for last in (0, 1, 13, 25, 100):
                self.assertEqual(exact(n, last), tuple(accumulate(shells(n, last))))

    def test_theta_bounds(self):
        for n, k in ((-1, 1), (0, -1), (21, 1), (3.5, 10), (3, MAXCUT + 1)):
            with self.assertRaises(ValueError):
                exact(n, k)
        with self.assertRaises(ValueError):
            ball(2, 10, Q(4), closed=True)

    def test_jacobi(self):
        for n, a in jacobi(1000).items():
            self.assertEqual(tuple(a), exact(n, 1000))

    def test_boundaries(self):
        self.assertEqual(ball(2, 4, Q(2), closed=False), 9)
        self.assertEqual(ball(2, 4, Q(2), closed=True), 13)
        self.assertEqual(shell(2, 4, Q(1), Q(2), closed=False), 4)
        self.assertEqual(shell(2, 4, Q(1), Q(2), closed=True), 12)
        self.assertEqual(shell(2, 4, Q(2), Q(2), closed=True), 4)
        self.assertEqual(shell(2, 4, Q(2), Q(2), closed=False), 0)
        self.assertEqual(pairs(2, 4, Q(2)), 7)
        self.assertEqual(ball(1, 0, 0, closed=False), 0)

    def test_unit_volumes(self):
        self.assertEqual(volumes(0).lo, 1)
        self.assertAlmostEqual(float(volumes(2).lo), pi)
        self.assertAlmostEqual(float(volumes(3).hi), 4 * pi / 3)
        for n in range(1, 41):
            self.assertGreater(volumes(n).lo, 0)
            self.assertLessEqual(volumes(n).lo, volumes(n).hi)

    def test_annuli(self):
        for dim in range(1, 11):
            for a, b in (
                (Q(1), Q(3)),
                (Q(3, 2), Q(8)),
                (Q(13), Q(13)),
                (Q(7, 6), Q(13, 9)),
                (Q(15), Q(20)),
            ):
                self.assertLessEqual(annulus(dim, a, b), shell(dim, 400, a, b, closed=False))
                self.assertGreaterEqual(outside(dim, a, b), shell(dim, 400, a, b, closed=True))
                self.assertLessEqual(channels(dim, b), pairs(dim, 400, b))
        self.assertEqual(annulus(0, 1, 10), 0)
        self.assertEqual(outside(0, 1, 10), 0)
        self.assertEqual(channels(0, 10), 1)

    def test_anisotropy(self):
        # Direct signed enumeration with actual masses at unequal radii.
        for n in (1, 2, 3):
            spectrum = [
                sum((i + 11) ** 2 * j * j for i, j in enumerate(k))
                for k in product(range(-6, 7), repeat=n)
            ]
            for cut in (None, 36):
                grid = Grid(2 * n, n, Q(11), Q(13), cut)
                N, L = counts(grid, 66, Q(2, 3), Q(5, 11))
                self.assertLessEqual(2 * N - 1, sum(x <= 20**2 for x in spectrum))
                self.assertLessEqual(L, sum(44**2 < x < 66**2 for x in spectrum))

    def test_edge_crossing(self):
        # A narrow one-dimensional annulus first gains a pole, then loses it.
        g = Grid(1, 0, Q(10), Q(10), 9)
        s = Search((Q(9, 10),), (Q(0),), "single", Q(0))
        x = Box(Q(1), Q(1))
        self.assertGreater(best(g, x, 11, s)[0], 1)
        self.assertEqual(best(g, x, 12, s)[0], 0)
        self.assertEqual(onset(g, x, x, s, 1, 12, Q(1))["first_ev"], 11)

    def test_continuous(self):
        x = Box(Q(100), Q(100))
        s = Search((Q(3, 4), Q(4, 5)), (Q(1, 4), Q(2, 5)), "nested", Q(0))
        for cut in (None, 900):
            g = Grid(5, 3, Q(1), Q(1), cut)
            u = whole(g, x, s, 1, 30)
            for i in range(1, u["energy_ev"] + 1):
                self.assertLessEqual(best(g, x, i, s)[0], Q(u["upper"]))

    def test_cell_monotonicity(self):
        scale = Box(Q(3000), Q(3001))
        for mode in ("single", "nested"):
            a = Search((Q(3, 4), Q(9, 10)), (Q(0), Q(1, 4), Q(2, 5)), mode, Q(1, 10))
            for d in (0, 1, 2, 5):
                g = Grid(5, d, Q(4), Q(41, 10))
                values = [best(g, scale, j, a)[0] for j in range(1, 121)]
                self.assertEqual(values, sorted(values))
                r = onset(g, scale, scale, a, 1, 120, Q(1))
                self.assertEqual(
                    r.get("first_ev"), next((i + 1 for i, t in enumerate(values) if t > 1), None)
                )


class PoleWeights(unittest.TestCase):
    def test_vertex(self):
        self.assertEqual(tensor()["on_shell"], "4*e**2")

    def test_flux(self):
        for k in range(100):
            u = Q(k, 200)
            b = velocity(u)
            self.assertLessEqual(b * b, 1 - 4 * u * u)
            self.assertGreater((b + Q(1, 10**12)) ** 2, 1 - 4 * u * u)
        with self.assertRaises(ValueError):
            velocity(Q(1, 2))

    def test_area(self):
        for edge in (Q(1, 10), Q(3, 4), Q(99, 100), Q(999999, 1000000)):
            self.assertEqual(area(edge, Q(0)), 1)
            for width in (Q(1), Q(1, 10), Q(1, 10000)):
                f = area(edge, width)
                self.assertGreater(f, 0)
                t = (1 - edge * edge) / width
                for q in (0, 0.1, 0.5, 0.8, 1):
                    self.assertLessEqual(float(f), (atan(q * t) + atan((1 - q) * t)) / pi + 1e-15)
        with self.assertRaises(ValueError):
            area(Q(1), Q(1))

    def test_weighted(self):
        for cut in (None, 10000):
            g = Grid(8, 4, Q(1), Q(1), cut)
            u = (Q(0), Q(1, 3), Q(2, 5), Q(9, 20))
            args = (g, 100, Q(9, 10))
            h = channel_set(*args, Search((), u, "single", Q(0)))[0]
            t, parts = channel_set(*args, Search((), u, "nested", Q(0)))
            self.assertGreater(t, h)
            self.assertEqual(
                t,
                sum(
                    n * (v - w)
                    for (_, n, v), w in zip(parts, [x[2] for x in parts[1:]] + [0], strict=True)
                ),
            )

    def test_shape(self):
        h = Box(Q(10), Q(10))
        for q in (Q(1, 2), Q(1)):
            self.assertIsNone(response(q, 8, 10, h))
        self.assertEqual(
            response(Q(4), 4, 10, h),
            {"overlap_max": "1/2", "power_max": "1/4", "spread_min_fm": "2"},
        )
        self.assertIsNone(response(Q(10), 0, 5, h))


class PoleStudy(unittest.TestCase):
    def test_parent(self):
        for fn in (poles.generate, poles.observe):
            with self.assertRaises(ValueError):
                fn({}, load("tower"))
            with self.assertRaises(ValueError):
                fn(saved("demo"), {"source": {}})
        with self.assertRaises(ValueError):
            poles.observe(saved("demo"), {})
        with self.assertRaises(ValueError):
            poles.observe(saved("tower"), {"sectors": ["hyper", "hyper"]})

    def test_bad_controls(self):
        for opts in (
            {"channel": "gluon"},
            {"extra": 0},
            {"width": 2},
            {"width": "-1/2"},
            {"step_ev": False},
            {"steps": 0},
            {"fractions": [0, 0]},
            {"fractions": ["0.5"]},
            {"bins": [0]},
            {"bins": [1]},
            {"retention": ["0.1", 1]},
            {"retention": [1, 0]},
            {"retention": [1, "1/4", "1/3"]},
            {"count": "sphere"},
            {"weighting": "equal"},
            {"targets_ev": [2, 1]},
            {"targets_ev": [True]},
            {"targets_ev": [1, 1]},
            {"steps": 10000},
            {"steps": 155},
        ):
            with self.assertRaises(ValueError, msg=str(opts)):
                poles.study(demo() | opts)

    def test_geometry(self):
        for change in (
            {"dimension": False},
            {"dimension": 0},
            {"wrapped": 21},
            {"log_radius": 1},
            {"gravity": 0},
            {"momentum_ev": [2, 1]},
            {"dimension": 31},
            {"dimension": 41, "wrapped": 1},
            {"another": 2},
        ):
            with self.assertRaises(ValueError):
                poles.study(demo() | {"geometry": geometry(19) | change})

    def test_unknown_input(self):
        with self.assertRaises(ValueError):
            poles.audit(None)
        with self.assertRaises(ValueError):
            poles.plan([])
        with self.assertRaises(ValueError):
            poles.study(demo() | {"source": {}})

    def test_no_transverse(self):
        for r in saved("bulk")["rows"]:
            self.assertEqual(r["continuous"]["upper"], "0")
            self.assertTrue(all(x["poles"] == 0 and x["shape"] is None for x in r["tests"]))

    def test_no_width_ceiling(self):
        for r in saved("broad")["rows"]:
            self.assertIsNone(r["continuous"])
            self.assertTrue(all(x["single_ceiling"] is None for x in r["tests"]))

    def test_controls(self):
        for r in saved("zero")["rows"] + saved("point")["rows"]:
            self.assertTrue(all(x["effective"] == "1" for x in r["tests"]))
        for r in saved("weighted")["rows"]:
            self.assertLess(r["continuous"]["energy_ev"], r["search"][0]["first_ev"])
            x = r["search"][0]["witness"]
            self.assertLess(Q(x["single_ceiling"]), Q(1, 10**16))
            self.assertGreater(Q(x["average"]), 1)

    def test_independent(self):
        z = saved("cutoff")["rows"][0]
        a = jacobi(z["cut"])
        t = z["tests"][-1]
        exact_counts(z, t, a)
        t["poles"] += 2
        with self.assertRaises(ValueError):
            exact_counts(z, t, a)

    def test_tamper(self):
        z = saved("demo")
        for key in ("continuous", "search", "tests", "delta"):
            q = deepcopy(z)
            del q["rows"][0][key]
            with self.assertRaises(ValueError):
                poles.audit(q)
        z["rows"][0]["search"][0]["witness"]["layers"][0][1] += 1
        with self.assertRaises(ValueError):
            poles_lean.certificate(z)

    def test_integration(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/poles.json").read_text())
        r = z["results"]
        metadata = validate(r)
        self.assertEqual(metadata, saved("controls"))
        svg = figure(r, metadata)
        self.assertEqual(svg, (OUT / "bands.svg").read_text())
        ElementTree.fromstring(svg)
        for k in inputs():
            self.assertEqual(r[k], saved(k))

    def test_certificates(self):
        for k in PROOFS:
            p = poles_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("PoleLaw.coherent", p)
            self.assertIn("decide +kernel", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "a.json"
            p = Path(d) / "a.lean"
            self.assertEqual(
                poles.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertIn("excess", stream.getvalue())
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(poles.main(["--audit", str(j)]), 0)
            self.assertEqual(poles.main(["--resume", str(j), "--read", str(EX / "bulk.toml")]), 0)
            self.assertIn("open", stream.getvalue())
