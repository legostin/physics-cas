import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
from xml.etree import ElementTree

from physics_cas import commands, lab, sumrule, sumrule_lean, workflow
from physics_cas.sumrule_bounds import bands, count, dual, isolated, moment, search
from physics_cas.sumrule_shells import frames, joint, multiplicities, types
from research.sumrule_audit import brute, ctx, kernel, nodes, sample, verify_row
from research.sumrule_checks import PROOFS, validate
from research.sumrule_figure import figure
from research.sumrule_inputs import EX, FLOW, OUT, ROOT, demo, inputs, load


def saved(name):
    return json.loads((OUT / f"{name}.json").read_text())


def example(**kw):
    return sumrule.study(demo() | kw)["rows"][0]


def system(d=3, b=1, cut=5):
    return tuple(frames(d, cut, Q(1), Q(b)))


class Overlaps(unittest.TestCase):
    def test_distinct_orbits(self):
        for d in range(1, 5):
            for k in range(1, 10):
                support = list(types(d, k))
                self.assertEqual(len(support), len(set(support)))
                direct = {
                    tuple(sorted(map(abs, v), reverse=True))
                    for v in product(range(-3, 4), repeat=d)
                    if sum(x * x for x in v) <= k
                }
                self.assertEqual(set(support), direct)

    def test_joint(self):
        for change in ((0, 1), (2, 2), (0, 0, 0), (3, 1, 1), (6, 6, 6)):
            count = {}
            for v in product(range(-3, 4), repeat=len(change)):
                p = sum(x * x for x in v)
                q = sum((x + y) ** 2 for x, y in zip(change, v, strict=True))
                if max(p, q) <= 9:
                    count[p, q] = count.get((p, q), 0) + 1
            self.assertEqual(
                joint(change, 9), tuple((a, b, m) for (a, b), m in sorted(count.items()))
            )

    def test_shells(self):
        for d in range(1, 6):
            a, m = brute(d, 9)
            for f in system(d, cut=9):
                n, s, peak = a[f.degree]
                self.assertEqual((f.count, f.squares), (n, s))
                self.assertEqual(f.overlap, max((1 + b) * w for b, w in peak.items()))
            self.assertEqual(m["ordered_pairs"], m["vectors"] * (m["vectors"] - 1))

    def test_difference_weight(self):
        g = system(9, cut=3)
        self.assertEqual([f.count for f in g], [18, 162, 834])
        self.assertEqual([f.overlap for f in g], [6, 90, 678])
        self.assertEqual(g[1].repetitions, 30)
        self.assertEqual([t.degree for t in system(1, cut=8)], [1, 4])
        self.assertFalse(multiplicities(8, 0)[0])

    def test_coherent_gram(self):
        # In one dimension compare the actual sum of squared off-diagonal
        # entries for an arbitrary positive discrete distribution.
        rule = [(1, 1), (2, 5), (4, 2), (7, 6)]
        E = lambda h: ctx.fsum(w * ctx.expj(ctx.pi * h * x / 5) for x, w in rule) / 14
        seq = [ctx.zero] + [abs(E(i)) ** 2 for i in range(1, 7)]
        for f in system(1, cut=9):
            support = [i for i in range(-3, 4) if 1 <= i * i <= f.degree]
            V = 2 * ctx.fsum(seq[j] / (1 + j * j) for j in range(1, 7))
            norm = ctx.fsum(seq[abs(i - j)] for i in support for j in support)
            self.assertLessEqual(norm, V * float(f.overlap))
            self.assertLessEqual(ctx.fsum(seq[abs(i)] for i in support), V * float(f.loss))


class Spectral(unittest.TestCase):
    def test_threshold(self):
        f = system(1, cut=1)[0]
        self.assertEqual(count(f, Q(1, 8), Q(0)), 0)
        self.assertEqual(count(f, Q(1, 9), Q(0)), 1)
        self.assertEqual(count(f, Q(1, 16), Q(0)), 1)
        self.assertEqual(count(f, Q(1, 17), Q(0)), 2)

    def test_zero_charge_count(self):
        f = system(1, cut=1)[0]
        self.assertEqual(count(f, Q(1), Q(100)), 0)
        r = example(geometry={"wrapped": 9, "kk_ev": [1, 1]}, direct=[0, 1000], limits_ev=[700000])
        self.assertTrue(r["frames"])
        self.assertTrue(
            all(
                Q(t["stiffness_min_empty"]) == 0 and t["partners"] == 0
                for t in r["windows"][0]["charges"]
            )
        )

    def test_count_optimal_rounding(self):
        rng = Random(970)
        for _ in range(200):
            f = rng.choice(system(4))
            z = Q(1, rng.randrange(5, 100))
            D = Q(rng.randrange(2000), 100)
            x = (1 - 4 * z) * (f.count - f.loss * D) - 4 * z * f.cost
            m = count(f, z, D)
            self.assertTrue(m >= x or (x - m) ** 2 <= f.overlap * D * m)
            if m:
                self.assertLess(m - 1, x)
                self.assertGreater((x - m + 1) ** 2, (m - 1) * D * f.overlap)

    def test_no_partner(self):
        for z in (Q(1, 7), Q(1, 11), Q(1, 16), Q(1, 23)):
            f = system(4)
            r = Q(isolated(f, z)["direct_min"])
            if r:
                self.assertGreater(max(count(g, z, r / 2) for g in f), 0)
                self.assertFalse(any(count(g, z, 2 * r) for g in f))

    def test_disjoint(self):
        for b in (Q(1, 5), 1, 4):
            lower = Q(1, 40)
            last = Q(1, 4)
            for p in bands(system(9, b), lower):
                self.assertTrue(lower <= p.lo < p.hi <= last)
                last = p.lo
                self.assertGreater(p.income, 0)

    def test_kernel(self):
        for value in ("0.1", "0.5", "1", "2", "4", "16", "25"):
            s = ctx.mpf(value)
            exact = kernel(s, nodes(48))
            self.assertGreater(exact, 5 / (24 * (1 + s)))

    def test_band_moments(self):
        for lo, hi in ((Q(1, 100), Q(1, 5)), (Q(0), Q(1, 4))):
            a, b = moment(lo, hi)
            x, y = ctx.mpf(str(lo)), ctx.mpf(str(hi))
            for k, t in enumerate((a, b)):
                v = ctx.quad(lambda z, k=k: (1 - z) * z**k, [x, y])
                self.assertLess(abs(v - ctx.mpf(str(t))), ctx.mpf("1e-44"))

    def test_unknown_eliminated(self):
        loop, weight = Q(1, 3000), Q(1, 3000000)
        seq = tuple(bands(system(4), Q(1, 50)))
        a, t = dual(seq, loop, weight)
        x, y, w = (
            weight * sum(getattr(k, key) for k in seq) for key in ("income", "cost", "covariance")
        )
        for d in (Q(0), Q(1, 3000), Q(1, 10), Q(1), Q(100)):
            self.assertGreaterEqual(loop * d + max(0, (x - (y + w / (4 * t)) * d) / (1 + t)), a)
        self.assertEqual(dual(seq, loop, 0), (0, 0))

    def test_combine(self):
        f = system(5, cut=6)
        var = f, Q(1, 25), Q(1, 2500), Q(1, 2000000)
        a = search(*var, "combine")
        b = search(*var, "single")
        self.assertEqual((a["tested"], b["tested"]), (63, 6))
        self.assertGreater(Q(a["lower"]), Q(b["lower"]))

    def test_uniform(self):
        self.assertEqual(sample(0, 4), (0, 162, 1))
        v, n, gap = sample(6, 12)
        self.assertEqual(n, 0)
        self.assertGreater(gap, 3)
        self.assertGreater(v, 1000)


class ChargeStudy(unittest.TestCase):
    def test_validation(self):
        for opts in (
            {"axes": True},
            {"axes": 10},
            {"geometry": {}},
            {"electron_ev": [1, 0]},
            {"inverse_alpha": 0},
            {"stiffness": 0},
            {"vp_fraction": 2},
            {"strategy": "mixed"},
            {"limits_ev": [1, 1]},
            {"limits_ev": []},
            {"limits_ev": [True]},
            {"max_degree": 11},
            {"max_degree": 0},
            {"direct": [1]},
            {"direct": [0, 2, 1]},
            {"tolerance": 1},
            {"source": None},
            {"extra": 0},
        ):
            with self.assertRaises(ValueError, msg=str(opts)):
                example(**opts)

    def test_parent(self):
        for fn in (sumrule.generate, sumrule.observe):
            with self.assertRaises(ValueError):
                fn({}, load("joint"))
            with self.assertRaises(ValueError):
                fn(saved("demo"), {"source": {}})
        with self.assertRaises(ValueError):
            sumrule.observe(saved("demo"), {})
        with self.assertRaises(ValueError):
            sumrule.study(load("joint") | {"source": {"channel": "point"}})
        with self.assertRaises(ValueError):
            sumrule.study(load("joint") | {"source": None})

    def test_large_threshold(self):
        r = example(geometry={"wrapped": 9, "kk_ev": [10**9, 10**9]})
        self.assertEqual(r["frames"], [])
        self.assertEqual(r["status"], "open")
        self.assertEqual(r["windows"][0]["isolated"]["direct_min"], "0")

    def test_silent(self):
        r = example()
        z = example(vp_fraction=0)
        self.assertEqual(r["status"], "excess")
        self.assertEqual(z["status"], "open")
        self.assertEqual(r["windows"][0]["charges"], z["windows"][0]["charges"])

    def test_margin(self):
        t = example()["windows"][0]
        self.assertEqual(Q(t["required_cancellation"]), Q(t["magnetic"]["lower"]) - Q("1e-11"))
        self.assertEqual(example(tolerance=t["magnetic"]["lower"])["status"], "open")

    def test_stiffness(self):
        t = example()["windows"][0]["charges"]
        self.assertGreater(Q(t[0]["stiffness_min_empty"]), Q("2.829"))
        z = example(stiffness=3, limits_ev=[2000000, 3000000])["windows"]
        self.assertEqual([w["status"] for w in z], ["open", "excess"])
        self.assertEqual(z[1]["charges"][3]["partners"], 32)

    def test_tamper(self):
        z = saved("demo")
        for key in ("direct_max", "partners", "stiffness_min_empty"):
            u = deepcopy(z)
            del u["rows"][0]["windows"][0]["charges"][3][key]
            with self.assertRaises(ValueError):
                sumrule.audit(u)
        z["rows"][0]["frames"][0]["overlap"] = "0"
        with self.assertRaises(ValueError):
            sumrule_lean.certificate(z)
        with self.assertRaises(ValueError):
            verify_row(z["rows"][0])

    def test_integration(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/sumrule.json").read_text())
        r = z["results"]
        metadata = validate(r)
        self.assertEqual(metadata, saved("controls"))
        svg = figure(r, metadata)
        self.assertEqual(svg, (OUT / "charge.svg").read_text())
        ElementTree.fromstring(svg)
        for k in inputs():
            self.assertEqual(r[k], saved(k))

    def test_certificates(self):
        for k in PROOFS:
            p = sumrule_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)
            self.assertIn("SumRule.localTerm", p)
            self.assertIn("decide +kernel", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "a.json"
            p = Path(d) / "a.lean"
            self.assertEqual(
                sumrule.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertIn("excess", stream.getvalue())
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(sumrule.main(["--audit", str(j)]), 0)
            self.assertEqual(
                sumrule.main(["--resume", str(j), "--read", str(EX / "stiff.toml")]), 0
            )
            self.assertIn("open", stream.getvalue())
