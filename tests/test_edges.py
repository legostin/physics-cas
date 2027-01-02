import contextlib
import io
import json
import math
import tempfile
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import edges, edges_check, edges_lean, lab, workflow
from physics_cas import edges_enclose as band
from research import edges_numerics as sim
from research.edges_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / (k + ".json")).read_text())


def wave(e, **kw):
    r = edges.study({"mode": "wave", "epsilon": e, **kw})
    edges_check.verify(r)
    return r


class Calibration(unittest.TestCase):
    def test_first(self):
        for eps in (1, "3/4", "1/8", "1/1000000000000000000000"):
            for n in (1, 2, 3, 4, "5.75", 10**18):
                r = wave(eps, rate=n)
                self.assertEqual(r["first_integer_bounds"], [3, 3])
                self.assertEqual(r["status"], "certified" if Q(n) >= 3 else "excluded")
                if Q(n) >= 3:
                    a, b = map(Q, r["mu_if_matched"])
                    self.assertGreater(a, 0)
                    self.assertLessEqual(a, b)
                    self.assertLess(b, Q(1, 16))
            self.assertEqual(wave(eps, rate="227/100")["status"], "unresolved")

    def test_boundaries(self):
        for d in ("1/2", "1/16", "1/20", "1/500", "1/1000000000000000000"):
            r = wave("1/2", max_mu=d)
            l, u = r["first_integer_bounds"]
            self.assertEqual(r["status"], "certified")
            self.assertEqual(wave("1/2", rate=l - 1, max_mu=d)["status"], "excluded")
            self.assertNotEqual(wave("1/2", rate=l, max_mu=d)["status"], "excluded")
            self.assertNotEqual(wave("1/2", rate=u - 1, max_mu=d)["status"], "certified")
            if d == "1/500":
                self.assertEqual([l, u], [33, 60])
        e = wave(1)
        for key in ("necessary_rate", "sufficient_above"):
            self.assertEqual(wave(1, rate=e[key])["status"], "unresolved")
        for j, k in [(edges.LOW, "unresolved"), (edges.HIGH, "certified")]:
            self.assertEqual(wave(1, rate=3, max_mu=str(j / 2))["status"], k)

    def test_intervals(self):
        # Including negative p−q. Only n≥2 is in the decision domain.
        pairs = [list(x) for x in combinations_with_replacement((-1, 1, 3), 2)]
        for p, q, r, s in product(pairs, pairs, ([1, 1], [1, 3], [2, 4]), (False, True)):
            a = edges.study({"mode": "moments", "p": p, "q": q, "r": r, "strict": s, "rate": "2.5"})
            edges_check.verify(a)

            def feasible(n, p=p, q=q, r=r, s=s):
                return [
                    ((n - 2) * z > 2 * (x - y) if s else (n - 2) * z >= 2 * (x - y))
                    for x, y, z in product(p, q, r)
                ]

            flags = feasible(Q(5, 2))
            for name, op in (("possible", any), ("guaranteed", all)):
                self.assertEqual(
                    a["first_" + name], next(i for i in range(2, 13) if op(feasible(i)))
                )
            self.assertEqual(
                a["status"],
                "guaranteed" if all(flags) else "possible" if any(flags) else "excluded",
            )

    def test_leverage(self):
        r = edges.study(load("demo"))
        self.assertEqual(r["recommended"], "p")
        self.assertEqual(r["first_guaranteed"], 22)
        self.assertEqual(edges.observe(r, load("refined"))["first_guaranteed"], 16)
        self.assertEqual([v["axis"] for v in r["halvings"]], list("pqr"))
        self.assertEqual(edges.study(load("strict"))["first_guaranteed"], 7)
        self.assertEqual(
            edges.observe(edges.study(load("strict")), load("exact"))["first_guaranteed"], 6
        )

    def test_bad(self):
        for s in [
            None,
            {},
            [],
            {"mode": "bad"},
            {"mode": "wave"},
            {"mode": "moments"},
            {"mode": "enclose"},
        ]:
            with self.assertRaises(ValueError):
                edges.study(s)
        for patch in (
            {"epsilon": 0},
            {"epsilon": "1.01"},
            {"epsilon": True},
            {"rate": "1.5"},
            {"rate": 0},
            {"rate": 0.5},
            {"max_mu": -1},
            {"max_mu": "1/0"},
            {"bits": 6},
        ):
            with self.assertRaises(ValueError):
                edges.study(load("fit") | patch)
        for patch in (
            {"rate": 1},
            {"strict": 1},
            {"p": [1]},
            {"q": [3, 2]},
            {"r": [0, 1]},
            {"q": [True, 1]},
            {"r": ["-1", "2"]},
            {"q": [2, 3, 4]},
        ):
            with self.assertRaises(ValueError):
                edges.study(load("demo") | patch)
        for patch in (
            {"rate": 1},
            {"epsilon": 0},
            {"epsilon": 2},
            {"bits": 19},
            {"bits": 5},
            {"bits": True},
            {"bits": "8"},
            {"strict": False},
        ):
            with self.assertRaises(ValueError):
                edges.study(load("coarse") | patch)
        for extra in ({}, None, [], {"mode": "moments"}):
            with self.assertRaises(ValueError):
                edges.observe(saved("fit"), extra)


class DirectedRounding(unittest.TestCase):
    def test_elementary(self):
        with localcontext() as ctx:
            ctx.prec = 65
            for i in range(1, 129):
                u = Decimal(i) / 256
                v = band.D / (1 + ((1 - 2 * u) / (u * (1 - u))).exp())
                a, b = band.step(i, 1024)
                self.assertLessEqual(a, v)
                self.assertLessEqual(v, b)
            for z in (0, 1, 15, 10**7, 10**13, band.D // 2, band.D):
                v = Decimal(z) / band.D
                x = v.sqrt().exp()
                true = band.D * ((x + 1 / x) / 2 - 1) / v if z else band.D // 2
                self.assertLessEqual(band.kernel(z, False), true)
                self.assertLessEqual(true, band.kernel(z, True))
            self.assertEqual(band.step(0, 1024), (0, 0))

    def test_shape(self):
        n = 1024
        h = band.plateau(n)
        g = band.envelope(h)
        self.assertEqual(h, h[::-1])
        self.assertEqual(len(g), n + 1)
        self.assertEqual(g[0], (0, 0))
        self.assertEqual(g[-1], (band.MASS, band.MASS))
        self.assertEqual(g[n // 2], (band.MASS // 2, band.MASS // 2))
        _, v, _, _ = sim.grid(n // 2)
        for i, (a, b) in enumerate(g):
            l, u = g[n - i]
            self.assertEqual((l + b, u + a), (band.MASS, band.MASS))
            self.assertLessEqual(a / band.D - 1e-10, v[i])
            self.assertLessEqual(v[i], b / band.D + 1e-10)

    def test_refine(self):
        for e in [Q(1), Q(1, 2), Q(1, 1024), Q(1, 10**25)]:
            mx, t, c = sim.sampled(float(e), 4096)
            width = 2
            for bits in (6, 8, 10, 12, 14):
                r = edges.study({"mode": "enclose", "epsilon": str(e), "bits": bits})
                edges_check.verify(r)
                a, b = map(Q, r["critical_interval"])
                self.assertLess(float(a), c)
                self.assertLess(c, float(b))
                self.assertLess(b - a, width)
                width = b - a
                for value, pair in zip([mx, *t], [r["peak"], *r["normalized_box"]], strict=True):
                    self.assertTrue(sim.inside(value, list(map(Q, pair))))
        with self.assertRaises(ValueError):
            band.enclose(Q(2), 8)

    def test_boundary(self):
        r = edges.study(load("coarse"))
        self.assertEqual(r["status"], "unresolved")
        for u in r["critical_interval"]:
            self.assertEqual(edges.observe(r, {"rate": u})["status"], "unresolved")
        a = edges.observe(r, load("under"))
        b = edges.observe(a, load("over"))
        self.assertEqual([a["status"], b["status"]], ["below", "above"])
        lo, hi = map(Q, b["critical_interval"])
        self.assertLess(Q("2.27027"), lo)
        self.assertLess(hi, Q("2.27038"))
        self.assertLess(hi - lo, Q(1, 10000))

    def test_shooting(self):
        for e in [1, 0.5, 1 / 32]:
            z = sim.compare(3, e, 1024)
            self.assertGreater(z["minimum"], 0)
            self.assertLess(z["mismatch"], 1e-7)
            _, (p, _, _), _ = sim.sampled(e, 1024)
            for n in (3, 10, 10000):
                a = sim.tune(512, n, e)[0] * (n - 1)
                self.assertLessEqual(float(edges.LOW), a)
                self.assertLessEqual(a, float(edges.HIGH))
                self.assertGreaterEqual(4 * p / 3 - a, -1e-13)
                self.assertLessEqual(
                    4 * p / 3 - a, 1.5 * float(edges.HIGH) ** 2 * e**2 / (n - 1) + 1e-13
                )
                self.assertTrue(math.isfinite(a))


class Replay(unittest.TestCase):
    def test_corrupt(self):
        for k, field, new in [
            ("demo", "halvings", []),
            ("demo", "first_possible", 5),
            ("demo", "first_guaranteed", 21),
            ("demo", "recommended", "r"),
            ("demo", "status", "guaranteed"),
            ("strict", "strict", False),
            ("under", "peak", ["16", "17"]),
            ("under", "critical_interval", ["2", "3"]),
            ("under", "normalized_box", [["1", "2"]] * 3),
            ("over", "status", "unresolved"),
            ("coarse", "bits", 18),
            ("cap", "first_integer_bounds", [32, 60]),
            ("unit", "reason", "cap"),
            ("fit", "mu_if_matched", ["0", "1"]),
            ("fit", "sufficient_above", "3"),
            ("impossible", "status", "certified"),
            ("open", "rate", "3"),
            ("large", "max_mu", "1/10"),
        ]:
            r = saved(k)
            self.assertNotEqual(r[field], new)
            r[field] = new
            for test in (edges_check.verify, edges.audit, edges_lean.certificate):
                with self.subTest(k=k, field=field, test=test), self.assertRaises(ValueError):
                    test(r)
        for k in ("demo", "fit", "under"):
            for item in saved(k):
                r = saved(k)
                del r[item]
                with self.assertRaises(ValueError):
                    edges.audit(r)

    def test_records(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/edges.json").read_text())
        ElementTree.parse(OUT / "threshold.svg")
        for k in inputs():
            r = saved(k)
            self.assertEqual(r, flow["results"][k])
            p = edges_lean.certificate(r)
            self.assertEqual(p, (EX / (k + ".lean")).read_text())
            self.assertNotIn("sorry", p)
            for name in (
                "integer",
                "rateLaw",
                "Schedule.first",
                "realThreshold",
                "smoothThreshold",
                "atBoundary",
            ):
                self.assertIn("#print axioms Beam.Edge." + name, p)
            self.assertEqual("Measured " in p, r["input"]["mode"] == "enclose")
            if r["input"]["mode"] == "moments":
                self.assertIn("Possible model", p)
                self.assertIn("Guaranteed model", p)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as log:
            path = Path(tmp) / "plan.json"
            out = Path(tmp) / "plan.lean"
            self.assertEqual(edges.main([str(EX / "coarse.toml"), "--json", str(path)]), 0)
            self.assertEqual(edges.main(["--audit", str(path)]), 0)
            self.assertEqual(edges.main(["--replay", str(path), "--emit", str(out)]), 0)
            self.assertEqual(
                edges.main(["--resume", str(path), "--read", str(EX / "under.toml")]), 0
            )
            for k in ("demo", "cap", "fit"):
                self.assertEqual(edges.main([str(EX / (k + ".toml"))]), 0)
            self.assertIn("CERTIFICATES_CHECKED", log.getvalue())
            self.assertIn("below", log.getvalue())
            self.assertIn("Measured ", out.read_text())
