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

from physics_cas import commands, workflow
from physics_cas import reciprocity as rc
from physics_cas import reciprocity_lean as lean
from physics_cas.contrast import dot
from physics_cas.dual_scale import minimize
from physics_cas.reciprocity_fit import T, analyze, assess, basis_fit, kernel, supported
from physics_cas.reciprocity_modes import assignments, generate
from physics_cas.reciprocity_rows import parse
from research.inputs_toml import section
from research.reciprocity_checks import PROOFS
from research.reciprocity_controls import (
    closure,
    enumerate_wraps,
    injection,
    subset_test,
)
from research.reciprocity_figure import figure
from research.reciprocity_inputs import FOUR, ROOT, geometry, inputs, toy

REPORT = ROOT / "reports/reciprocity"


def saved(key):
    return json.loads((REPORT / f"{key}.json").read_text())


class Polynomial(unittest.TestCase):
    def test_kernel(self):
        self.assertEqual(kernel([[1, T], [1, T]], Q(1)), None)
        self.assertEqual(kernel([[T], [-1]], Q(1))[0], Q(1, 2))
        self.assertEqual(kernel([[1, 0]], Q(1)), None)
        self.assertEqual(kernel([[T, 0]], Q(0)), None)
        self.assertIsNone(kernel([], Q(0)))

    def test_rounded_basis(self):
        rng = Random(691882)
        for case in range(40):
            n = rng.randrange(3, 6)

            def num():
                return Q(rng.randint(-20, 20), rng.randint(1, 13))

            rows = []
            for _ in range(rng.randint(16, 31)):
                x = tuple(num() for _ in range(n))
                err = abs(num()) + 1
                y = num() * (Q(1, 10**16) if case % 5 == 0 else 1)
                rows.extend([(x, (), err, y), (tuple(-v for v in x), (), err, -y)])
            v = basis_fit(rows, n)
            expected = minimize(rows, n)
            self.assertEqual(v.scale, expected.scale)
            self.assertEqual(v.scale, sum(rows[j][3] * q for j, q in v.prices.items()))
            for x, _, w, y in rows:
                self.assertGreaterEqual(dot(x, v.free) + w * v.scale, y)

    def test_primal_and_dual_on_random_segments(self):
        rng = Random(702231)
        for j in range(25):
            s = toy()

            def vector(fields=s["fields"]):
                return {k: rng.randrange(-3, 4) for k in fields}

            s["shift"] = {k: vector() for k in s["bodies"]}
            s["targets"] = {"mixed": [vector(), vector()]}
            s["depth"] = 1
            p = parse(s)
            seg = p.targets["mixed"]
            claim = analyze(p, seg)
            for l in range(-4, 5):
                t = Q(l, 4)
                v = supported(p, seg, t)
                self.assertGreaterEqual(v.cost, Q(claim["lower"]))
                if l == 0:
                    self.assertGreaterEqual(v.cost, Q(claim["upper"]))
                for u in (Q(0), Q(3, 7), Q(1)):
                    x = tuple(a + u * (b - a) for a, b in zip(*seg, strict=True))
                    self.assertGreaterEqual(supported(p, (x, x), t).cost, v.cost)
            for band in claim["pieces"]:
                if Q(band["lower"]):
                    terms = [(name, d, tuple(map(Q, w))) for name, d, w in band["terms"]]
                    self.assertEqual(assess(p, seg, terms, *map(Q, band["span"])), Q(band["lower"]))

    def test_cannot_trust_false_certificate(self):
        p = parse(toy())
        segment = p.targets["separate"]
        z = analyze(p, segment)
        a, b, c = z["pieces"][0]["terms"][0]
        with self.assertRaises(ValueError):
            assess(p, segment, [(a, b, list(map(Q, c)))], Q(0), Q(0))

    def test_continuous_zero_missed_by_vertices(self):
        spec = toy()
        spec["targets"] = {"line": [{"x": -7, "y": 1}, {"x": 10, "y": 1}]}
        r = rc.study(spec)
        self.assertEqual(r["upper"], "0")
        self.assertEqual(r["hypotheses"]["line"]["weight"], "8/17")

    def test_calibration_gap_is_not_exclusion(self):
        spec = toy()
        spec["bodies"]["A"] = {"x": 1}
        spec["bodies"]["B"] = {"y": 2}
        spec["shift"] = {"B": {"y": 3}}
        spec["targets"] = {"both": {"x": 1, "y": 1}}
        spec["depth"] = 0
        r = rc.study(spec)
        self.assertEqual(r["lower"], "0")
        self.assertGreater(Q(r["upper"]), 0)
        self.assertEqual(r["hypotheses"]["both"]["status"], "unresolved")


class Algebra(unittest.TestCase):
    def test_reciprocal_for_any_gradients(self):
        rng = Random(4772)

        def vec(n):
            return [Q(rng.randrange(-20, 21), rng.randint(1, 3)) for _ in range(n)]

        for n, d in product((1, 2, 4, 13), (1, 2, 3)):
            s, t = vec(d), vec(d)
            x, m = vec(n), [vec(n) for _ in range(d)]

            def g(q, m=m, n=n, d=d):
                return [sum(q[j] * m[j][i] for j in range(d)) for i in range(n)]

            a, b = g(s), g(t)
            z = [dot(x, h) / 2 for h in m]
            primary = sum((x[i] + b[i]) * a[i] - (x[i] + a[i]) * b[i] for i in range(n))
            self.assertEqual(primary, 2 * (dot(s, z) - dot(t, z)))

    def test_analytic_toy_and_symmetry_switch(self):
        spec = toy()
        r = rc.study(spec)
        self.assertEqual(r["nominal"], {"visible": 1, "nuisance_rank": 3})
        self.assertEqual(r["hypotheses"]["separate"]["lower"], "1")
        self.assertEqual(r["hypotheses"]["invisible"]["upper"], "0")
        spec["symmetric"] = False
        z = rc.study(spec)
        self.assertEqual(z["nominal"]["visible"], 0)
        self.assertTrue(all(x["upper"] == "0" for x in z["hypotheses"].values()))

    def test_equality_margin(self):
        spec = toy()
        del spec["targets"]["invisible"]
        r = rc.study(spec)
        for width, status in [(1, "relaxed_fit"), ("0.999", "refuted")]:
            d = {s + "__" + k: [0, width] for k, s in product(spec["pairs"], spec["sources"])}
            self.assertEqual(rc.observe(r, {"opened": d})["status"], status)

    def test_single_channel(self):
        p = {
            "fields": ["x"],
            "sources": ["A"],
            "bodies": {"A": {}, "B": {"x": 1}},
            "pairs": {"d": ["B", "A"]},
            "targets": {"test": {"x": 2}},
        }
        z = rc.study(p)
        self.assertEqual(z["lower"], "4")
        self.assertEqual(z["design"]["minimal"], 1)
        self.assertIn("contrast", lean.certificate(z))

    def test_occupations(self):
        t, n, a = assignments(["Y", "L", "C"], [-1, 0, 1])
        self.assertEqual((t, n, len(a)), (36864, 64, 4))
        self.assertTrue(all(x["copies"] == 16 for x in a.values()))
        total, c = enumerate_wraps()
        self.assertEqual((total, sum(c.values())), (t, n))
        self.assertEqual(assignments(["Y"], [-1, 0])[1], 0)

    def test_geometry_asymmetric_range(self):
        g = geometry()
        g["parameters"]["nuclear"]["range"] = ["-0.02", "0.1"]
        spec, meta = generate(g)
        first = next(iter(spec["bodies"]))
        for sign, z in [(-1, Q(-2, 100)), (1, Q(1, 10))]:
            point = Q(spec["bodies"][first]["qcd"]) + sign * Q(spec["shift"][first]["qcd"])
            delta = Q(g["parameters"]["nuclear"]["bodies"][first]["qcd"])
            self.assertEqual(point, Q(g["bodies"][first]["qcd"]) + z * delta)
        self.assertEqual(meta["profiles"]["mixPNP"]["ratios"], ["125/14", "175/13"])

    def test_zero_clock_is_rejected(self):
        g = geometry()
        g["slopes"]["alpha"] = "hyper+weak"
        g["parameters"].pop("angle")
        with self.assertRaises(ValueError):
            generate(g)

    def test_invalid_geometry(self):
        for item in [
            {"sizes": [1]},
            {"rules": [-1, 0]},
            {"select": ["none"]},
            {"required": ["volume"]},
        ]:
            with self.assertRaises(ValueError):
                generate(geometry() | item)

    def test_invalid_specs(self):
        for x in [
            {"depth": False},
            {"depth": 6},
            {"symmetric": 1},
            {"bodies": {}},
            {"targets": {}},
            {"widths": {"other": 1}},
            {"widths": {"A__p": 0}},
            {"sources": ["A", "A"]},
            {"opened": {}},
            {"opened": {"B__q": [1, 0]}},
            {"fields": ["x", "x"]},
            {"shift": {"Wrong": {}}},
            {"sources": ["Absent"]},
            {"pairs": {"bad": ["A", "A"]}},
            {"free_signals": ["x", "y"]},
            {"free_signals": ["x"]},
            {"targets": {"d": [{}, {}, {}]}},
            {"geometry": geometry()},
            {"unavailable": True},
        ]:
            with self.assertRaises(ValueError):
                rc.study(toy() | x)


class Results(unittest.TestCase):
    def test_catalogue(self):
        s = rc.replay(REPORT / "survey.json")
        self.assertEqual(s["required"], list(FOUR))
        self.assertEqual(s["design"]["minimal"], 4)
        self.assertEqual(closure(s)["ratio"], s["lower"])
        self.assertEqual(s["generator"]["surviving"], 64)
        self.assertAlmostEqual(float(Q(s["lower"])), 0.000594003879748813)
        expected = saved("controls")["subsets"]
        self.assertEqual(subset_test(s), expected["survey"])
        self.assertEqual(subset_test(saved("third")), expected["third"])

    def test_wider_family(self):
        for k in ("single", "unrestricted", "electron"):
            self.assertTrue(all(v["upper"] == "0" for v in saved(k)["hypotheses"].values()))
        r = saved("third")
        self.assertEqual(r["nominal"]["visible"], 1)
        self.assertEqual(r["design"]["minimal"], 8)
        self.assertEqual(r["design"]["tested"], 36)
        self.assertEqual(r["design"]["rank_counts"], {"6": 10, "7": 26})
        self.assertAlmostEqual(float(Q(r["lower"])), 0.00027467575032484685)

    def test_holdout(self):
        x = inputs()
        r = rc.study(x["survey"])
        opened = rc.observe(r, x["injected"])
        self.assertEqual(opened["predictions"]["count"], 52)
        self.assertEqual(rc.observe(opened, x["later"]), saved("later"))
        broken = rc.observe(opened, x["changed"])
        self.assertEqual(broken, saved("changed"))
        self.assertEqual(set(broken["validation"]["failed"]), {"Sun__TA6V_PtRh"})
        self.assertGreater(Q(broken["validation"]["check"]["Sun__TA6V_PtRh"]["lower"]), 49)
        for w in [x["injected"], {"later": {FOUR[0]: [0, 1]}}, {"later": {}}]:
            with self.assertRaises(ValueError):
                rc.observe(opened, w)
        with self.assertRaises(ValueError):
            rc.observe(broken, x["later"])

    def test_prediction_calibration(self):
        spec = toy()
        spec["bodies"]["X"] = {"x": 2, "y": 3}
        spec["shift"] = {"X": {"x": 1}, "A": {"x": "1/2"}}
        spec["pairs"]["extra"] = ["X", "O"]
        opened = {"A__p": [10, 1], "A__q": [-1, 1]}
        r = rc.study(spec | {"opened": opened})
        self.assertEqual(set(r["predictions"]["bands"]), {"A__extra"})
        a, b = map(Q, r["predictions"]["bands"]["A__extra"])
        for i in range(-10, 11):
            for x, y in product((9, 11), (-2, 0)):
                t = Q(i, 10)
                val = (2 + t) * x / (1 + t / 2) + 3 * y
                self.assertTrue(a <= val <= b)
        spec["shift"]["A"]["x"] = 2
        self.assertEqual(rc.study(spec | {"opened": opened})["predictions"]["count"], 0)

    def test_broken_evidence(self):
        r = saved("injected")
        bad = deepcopy(r)
        bad["predictions"]["bands"].popitem()
        with self.assertRaises(ValueError):
            rc.audit(bad)
        d = deepcopy(r)
        d["hypotheses"]["mixPPN"]["pieces"][0]["terms"][0][1] *= -1
        with self.assertRaises(ValueError):
            rc.audit(d)

    def test_published(self):
        from research.reciprocity_inputs import FLOW

        cases = json.loads((ROOT / "reports/workflow/reciprocity.json").read_text())["results"]
        self.assertEqual(workflow.run(FLOW, through="survey")["results"]["survey"], cases["survey"])
        for k in cases:
            if k != "models":
                self.assertEqual(cases[k], saved(k))
        self.assertEqual(injection(cases), saved("controls")["injection"])
        self.assertEqual(figure(cases, saved("controls")), (REPORT / "sources.svg").read_text())
        for k in PROOFS:
            text = (ROOT / f"examples/reciprocity/{k}.lean").read_text()
            self.assertIn("Generated.constraints", text)
            self.assertNotIn("sorry", text)

    def test_toml(self):
        import tomllib

        for f, v in inputs().items():
            self.assertEqual(tomllib.loads(section(v)), v)
            self.assertEqual(
                tomllib.loads((ROOT / f"examples/reciprocity/{f}.toml").read_text()), v
            )
        with self.assertRaises(ValueError):
            section({"illegal[]": []})

    def test_commands(self):
        with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()):
            out = Path(folder) / "plan.json"
            proof = Path(folder) / "proof.lean"
            self.assertEqual(
                rc.main([str(ROOT / "examples/reciprocity/survey.toml"), "--json", str(out)]), 0
            )
            self.assertTrue(commands.replay_one(out)["ok"])
            self.assertEqual(rc.main(["--audit", str(out)]), 0)
            self.assertEqual(
                rc.main(
                    [
                        "--resume",
                        str(out),
                        "--read",
                        str(ROOT / "examples/reciprocity/null.toml"),
                        "--emit",
                        str(proof),
                    ]
                ),
                0,
            )
            self.assertEqual(
                proof.read_bytes(), (ROOT / "examples/reciprocity/null.lean").read_bytes()
            )
