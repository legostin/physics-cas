import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import casimir, casimir_lean, commands, lab, workflow
from physics_cas.casimir_bounds import matrix
from physics_cas.casimir_masses import vacuum_matrix
from physics_cas.casimir_phases import classify, orient
from physics_cas.casimir_profiles import Block, active, cyclic, powers, ring, traces
from physics_cas.casimir_shells import (
    constant,
    logarithm,
    prefactor,
    relative,
    shells,
    spectrum,
    stirling,
    tail,
)
from physics_cas.shield_fourier import Group
from physics_cas.vacuum_series import Box
from research.casimir_audit import matter
from research.casimir_checks import PROOFS, validate
from research.casimir_figure import figure
from research.casimir_heat import CTX, hessian, inside
from research.casimir_inputs import EX, FLOW, OUT, ROOT, demo, scenario, setup
from research.casimir_momentum import certificate


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def fixed(r):
    return r["branches"]["fixed"]


def mid(d):
    a, b = map(Q, d)
    return (a + b) / 2


class Shells(unittest.TestCase):
    def test_integer_lattice(self):
        n = 4
        z = [0] * 17
        for v in product(range(-4, 5), repeat=n):
            m = sum(t * t for t in v)
            if m < len(z):
                z[m] += 1
        self.assertEqual(tuple(z), shells(n, 16))
        self.assertEqual(z[1], 2 * n)

    def test_logarithm(self):
        # Independent Jacobi product T=prod (1-q^2k) (1+q^(2k-1))^2.
        out = [0] * 101
        for d in range(1, 101):
            for k in range(1, 101 // d + 1):
                if d * k <= 100:
                    out[d * k] += 2 * d * (-1) ** (k - 1) if d % 2 else -d
        self.assertEqual(logarithm(100), tuple(out))

    def test_stirling(self):
        for n in range(12):
            for k, z in enumerate(stirling(n)):
                self.assertEqual(
                    z * factorial(k), sum((-1) ** (k - i) * comb(k, i) * i**n for i in range(k + 1))
                )

    def test_axes(self):
        # On the first shell sum_i 2 exp(-(n+4)*r_i) has no mixed powers.
        for n in (2, 7, 15, 45):
            self.assertEqual(constant(n, 1, ()), Box(Q(2 * n), Q(2 * n)))
            for k in range(1, 9):
                z = constant(n, 1, (k,))
                t = Q(2 * (-n - 4) ** k, factorial(k))
                self.assertLessEqual(z.lo, t)
                self.assertGreaterEqual(z.hi, t)
            for parts in ((1, 1), (1, 2), (2, 2, 3)):
                self.assertEqual(constant(n, 1, parts), Box(Q(0), Q(0)))

    def test_circle_zeta_normalization(self):
        for cut in (16, 32, 128):
            z, e = spectrum(1, cut)
            f = prefactor(1)
            a = 3 * CTX.zeta(5) / (64 * CTX.pi**6)
            self.assertLess(CTX.mpf(str(z.lo * f.lo)), a)
            self.assertGreater(CTX.mpf(str((z.hi + e) * f.hi)), a)

    def test_tail(self):
        for n in (1, 3, 8, 15, 27, 36, 64):
            low, e = spectrum(n, 64)
            high, d = spectrum(n, 192)
            self.assertGreater(e, d)
            self.assertLess(high.hi, low.lo + e)
            self.assertGreater(high.lo, low.hi)
        with self.assertRaises(ValueError):
            tail(35, 34)

    def test_relative_rounding(self):
        for t in (-1, 1):
            y = Q(t, 10**106)
            z = relative(Box(y, y))
            self.assertLessEqual(z.lo, y)
            self.assertLessEqual(y, z.hi)
            self.assertLess(z.hi - z.lo, abs(y) * Q(1, 10**30))


class Angular(unittest.TestCase):
    def setUp(self):
        self.a = active(Group(10, 1, 4))
        self.b = cyclic(10, 5, 2, 1, 2)
        self.x = Box(Q(0), Q(1, 40000))

    def test_cubic(self):
        g = powers(self.b, 4)
        self.assertEqual(g[0], (0, 0, 0, 0))
        self.assertEqual(g[1], (Q(25, 8), 0, 0, 0))
        self.assertEqual(g[2], (Q(45, 16), Q(-45, 2), Q(-15, 4), Q(-135, 16)))
        for signs in product((-1, 1), repeat=2):
            a, b = orient((self.a, self.b), signs)
            z = powers(b, 4)[2]
            self.assertEqual(z[0], Q(15, 16) * (2 * signs[0] + signs[1]))
            self.assertEqual(powers(a, 8)[3], (Q(215, 8), Q(-15, 8), Q(-15, 8), Q(-15, 8)))

    def test_soft_direction(self):
        _, _, w = traces((self.a, self.b), self.x, (1, -1), 10)
        self.assertEqual(w[0], (3, 1, 3, Q(-375, 16)))
        self.assertEqual(min(t[0] for t in w if t[1] == 0), 10)

    def test_missing_cubic(self):
        t = cyclic(10, 10, 1, 1, 4)
        _, _, a = traces((self.a, t), self.x, (1, 1), 10)
        _, _, b = traces((self.a, t), self.x, (1, -1), 10)
        self.assertEqual((a[0][0], b[0][0]), (4, 5))

    def test_phase_classes(self):
        for h in (2, 3):
            offsets = set()
            for i, j in product((0, 5), repeat=2):
                for k in range(5):
                    m, n = (i + 2 * k) % 10, (j + 2 * h * k) % 10
                    e = 1 if h == 2 else -1
                    self.assertEqual((2 * m - e * n) % 5, 0)
                    self.assertEqual((m + 2 * e * n) % 5, 0)
                    offsets.add((m, n))
            self.assertEqual(len(offsets), 20)

    def test_stationarity_grid_and_random_offset(self):
        z = demo()
        for k in ("pp", "pm", "mp", "mm"):
            for phase in ((0, 0), (2 * CTX.pi / 5, 4 * CTX.pi / 5)):
                p = hessian(z["blocks"], z["scale_sq"], k, size=24, phase=phase)
                self.assertLess(max(map(abs, p[:2])), 1e-50)
        p = hessian(z["blocks"], z["scale_sq"], "pp", size=24, phase=(1, 2))
        self.assertGreater(max(map(abs, p[:2])), 1e-9)

    def test_gap_resolution(self):
        a, b = self.a, self.b
        z = classify((a, b), self.x, 96, 5)
        self.assertTrue(z["complete"])
        self.assertLess(Q(z["error"]), Q(z["leading"]))
        self.assertFalse(classify((a, b), self.x, 16, 0)["complete"])

    def test_nontrivial_block(self):
        block = Block(
            Group(5, 2, 2),
            1,
            Q(1, 9),
            Q(0),
            ((1, 3, 2, 1, Q(1)), (2, -1, 0, 1, Q(-1, 2)), (1, 1, 1, 0, Q(1, 5))),
        )
        z = casimir.study(setup([block]))
        inside(fixed(z), z["blocks"], "1/40000", "fixed")

    def test_independent_orbits(self):
        r = saved("late")
        a, b = [z["order"] for z in fixed(r)["loop"]["directions"][2:]]
        self.assertEqual((a, b), (8, 10))
        self.assertEqual(r["status"], "saddle")
        g = self.a.group
        self.assertTrue(g.survives((20, 0)) and g.survives((0, 15)))
        self.assertEqual(fixed(r)["loop"]["dimension"], 45)

    def test_first_order_for_rings(self):
        for p in range(3, 16):
            r = ring(0, p, 2, 0)
            self.assertEqual(r.record(), Block.parse(r.record(), self.x.hi).record())
            _, _, w = traces([r], self.x, (1, 0), 16)
            self.assertEqual(w[0][0], p)

    def test_rotation_avoids_false_sign(self):
        def a(x, y):
            return {"order": 3, "curvature": [str(x), str(y)]}

        # A loose axis enclosure contains zero. Both diagonal directions have a sign.
        z = matrix([a(-1, 2), a(1, 1), a(3, 4), a(3, 4)], self.x)
        self.assertEqual(z["status"], "minimum")

    def test_bad_profile(self):
        d = demo()
        for extra in (
            {"domain": "wrong"},
            {"scale_sq": -1},
            {"cut": False},
            {"cut": 14},
            {"depth": 7},
            {"depth": True},
            {"blocks": []},
            {"new": 1},
            {"phases": "all"},
        ):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                casimir.study(d | extra)
        for extra in (
            {"weight": 0},
            {"square": [1, -1]},
            {"scheme": [2, 2, 2]},
            {"waves": [[1, 0, 0, 0, 1]]},
            {"waves": [[1, 2, 1, 0, 0]]},
            {"square": [0, 0]},
            {"weight": "1"},
            {"waves": []},
        ):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                Block.parse(self.a.record() | extra, self.x.hi)


class Competition(unittest.TestCase):
    def test_old_exponential(self):
        for p, q, r, d in ((10, 1, 4, -5), (10, 1, 6, -7), (5, 2, 2, 5), (5, 2, 3, 7)):
            for s in ("1/40000", "1/100000000000"):
                x = Q(s)
                z = vacuum_matrix(Group(p, q, r), Box(Q(d), Q(d)), Box(x, x))
                raw = matter((p, q, r), d, CTX.mpf(s))
                for row, w in zip(z, raw, strict=True):
                    y = w / CTX.mpf(s) ** (row["order"] // 2)
                    a, b = map(CTX.mpf, row["curvature"])
                    self.assertLessEqual(a, y)
                    self.assertLessEqual(y, b)

    def test_exact_cancellation(self):
        r = fixed(saved("cancel"))
        c = r["comparison"]
        self.assertEqual(c["vacuum"], c["total"]["entries"])
        self.assertEqual(c["clock"]["test"], "passes")
        self.assertNotIn("upper", c)

    def test_scalar_and_gravity(self):
        for k in ("pp", "pm", "mm", "mp"):
            a, b = [saved(i)["branches"][k]["comparison"]["upper"] for i in ("allscan0", "gravity")]
            self.assertAlmostEqual(float((Q(a) / Q(b)) ** 4), 152, places=11)
        self.assertEqual(saved("negative")["branches"]["pp"]["verdict"], "clock")
        self.assertEqual(saved("negative")["branches"]["mm"]["verdict"], "maximum")

    def test_phase_independent_bound(self):
        z = saved("controls")
        self.assertLess(Q(z["upper"]), Q("0.0161"))
        self.assertEqual(len(z["statistics"]), 8)
        for g in z["statistics"].values():
            for ss in g.values():
                self.assertEqual(len(ss), 4)
                self.assertLessEqual(max(map(Q, ss.values())), Q(z["upper"]))

    def test_flip_crossing(self):
        for k in ("Base", "High"):
            r = saved("point" + k)
            self.assertEqual(fixed(r)["comparison"]["total"]["status"], "maximum")
            self.assertEqual(fixed(saved("lower" + k))["comparison"]["total"]["status"], "minimum")
            self.assertEqual(fixed(saved("upper" + k))["comparison"]["total"]["status"], "saddle")

    def test_orientation_and_domain(self):
        r = saved("fixed")
        for d in (
            {"count": True},
            {"coupling": [5, 7]},
            {"ratio": "-1/2"},
            {"coupling": [-9, -5]},
            {"scheme": [10, 1, 6]},
            {"ratio": 0, "count": 0},
        ):
            with self.subTest(change=d), self.assertRaises(ValueError):
                casimir.observe(r, d)
        with self.assertRaises(ValueError):
            casimir.observe(saved("allscan0"), {"ratio": 0})
        with self.assertRaises(ValueError):
            casimir.observe(saved("allscan0"), {"count": 0})
        with self.assertRaises(ValueError):
            casimir.observe(saved("tenMore"), {"phases": "all"})

    def test_tightening(self):
        old = saved("demoLoop")
        u = casimir.observe(old, {"cut": 192})
        for a, b in zip(
            fixed(old)["loop"]["directions"], fixed(u)["loop"]["directions"], strict=True
        ):
            self.assertGreater(Q(a["lattice_error"]), Q(b["lattice_error"]))
            self.assertLess(Q(a["curvature"][0]), Q(b["curvature"][0]))
            self.assertGreater(Q(a["curvature"][1]), Q(b["curvature"][1]))

    def test_direct_without_clock(self):
        d = demo() | {"sector": scenario([10, 1, 4])["sector"] | {"ratio": 0}}
        self.assertEqual(casimir.study(d)["status"], "stable")


class Integration(unittest.TestCase):
    def test_round_caps_up(self):
        for n in (Q(1, 3), Q(173, 10**22), Q(1, 10**500 + 3), Q(10**500 + 1, 3)):
            z = Q(casimir.display_upper(n))
            self.assertGreaterEqual(z, n)
            self.assertLess(z, n * Q("1.0000001"))

    def test_momentum(self):
        data = saved("controls")["momentum"]
        self.assertEqual(len(data["conditions"]), 64)
        self.assertEqual(max(t["upper_ev"] for t in data["trials"].values()), 31640)
        self.assertEqual(data["trials"]["base"]["upper_ev"], 14686)
        self.assertEqual(certificate(data), (EX / "momentum.lean").read_text())

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/casimir.json").read_text())
        r = z["results"]
        a = validate(r)
        self.assertEqual(a, saved("controls"))
        svg = figure(r, a)
        self.assertEqual(svg, (OUT / "phases.svg").read_text())
        ElementTree.fromstring(svg)
        for k in PROOFS:
            self.assertEqual(saved(k), r[k])

    def test_proof_generation(self):
        for k in PROOFS:
            p = casimir_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)

    def test_corruption(self):
        for f in (
            lambda z: z.update(status="minimum"),
            lambda z: z["branches"]["fixed"]["loop"].update(tail="0"),
            lambda z: z["blocks"].pop(),
            lambda z: z["input"].update(cut=95),
        ):
            d = saved("demoLoop")
            f(d)
            with self.assertRaises(ValueError):
                casimir.audit(d)
            with self.assertRaises(ValueError):
                casimir_lean.certificate(d)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demoLoop.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            p = Path(d) / "out.json"
            e = Path(d) / "out.lean"
            self.assertEqual(
                casimir.main([str(EX / "demoLoop.toml"), "--json", str(p), "--emit", str(e)]), 0
            )
            self.assertIn("окружностей 15", stream.getvalue())
            self.assertEqual(e.read_text(), (EX / "demoLoop.lean").read_text())
            self.assertEqual(casimir.main(["--audit", str(p)]), 0)
            self.assertEqual(
                casimir.main(
                    ["--resume", str(OUT / "fixed.json"), "--read", str(EX / "cancel.toml")]
                ),
                0,
            )
