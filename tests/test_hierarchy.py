import io
import json
import math
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random

from physics_cas import commands, hierarchy_lean, lab, workflow
from physics_cas import hierarchy as api
from physics_cas import hierarchy_fit as fit
from physics_cas.tone_data import PI
from research.hierarchy_checks import PROOFS, validate
from research.hierarchy_figure import figure
from research.hierarchy_inputs import FLOW, ROOT, limits, local
from research.hierarchy_source import independently, shrink

REPORT = ROOT / "reports/hierarchy"
EX = ROOT / "examples/hierarchy"


def saved(name):
    return json.loads((REPORT / f"{name}.json").read_text())


def brute(lines, denom):
    lines = [*lines, fit.Line(0, 0, -1)]
    values = {Q(0)}
    for x, y in combinations(lines, 2):
        if x.slope != y.slope:
            v = Q(x.gap - y.gap, y.slope - x.slope)
            if v >= 0:
                values.add(v)
    return min(max(row.gap + row.slope * t for row in lines) for t in values) / denom


def random_data(rng, n=7):
    sample = {"first": {}, "last": {}}
    for i in range(n):
        t = rng.randint(-8, 8)
        sample["first" if i % 2 else "last"][f"a{i}"] = [
            t,
            t + rng.randrange(4),
            rng.randint(-20, 20),
            rng.randint(1, 4),
            "1/10",
        ]
    return {"series": sample, "multiplier": "2/3"}


class SolverTests(unittest.TestCase):
    def test_solve_random(self):
        rng = Random(1209)
        for _ in range(450):
            rows = [
                fit.Line(rng.randint(-5, 8), rng.randint(-4, 4), i)
                for i in range(rng.randrange(12))
            ]
            denom = rng.randint(1, 5)
            value, v, mix = fit.solve(rows, denom)
            self.assertEqual(value, brute(rows, denom))
            self.assertTrue(v >= 0 and all(r.gap + r.slope * v <= value * denom for r in rows))
            if value:
                self.assertEqual(sum(w for _, w in mix), 1)
                self.assertTrue(all(w > 0 for _, w in mix))
                self.assertEqual(sum(rows[i].gap * w for i, w in mix), value * denom)
                self.assertGreaterEqual(sum(rows[i].slope * w for i, w in mix), 0)

    def test_continuous(self):
        rng = Random(305)
        for _ in range(28):
            rows, cuts, _ = api.data(random_data(rng))
            paths = {s: fit.frontier(cuts, s) for s in (-1, 1)}
            for j in (Q(0), Q(1, 10), Q(4), Q(27), Q(300)):
                price = fit.query(paths, j)
                for s in paths:
                    direct = fit.trace(cuts, s, j, 0)[frozenset()]
                    self.assertEqual(
                        max(fit.price(w, j) for w in paths[s]["facets"]), Q(direct["lower"])
                    )
                    fit.offsets(rows, Q(direct["drift"]), Q(direct["lower"]), j)
                gate = fit.calibration(cuts, price, rows)
                self.assertEqual(gate["status"], "attained")
                minimum = Q(gate["minimum"])
                self.assertLessEqual(minimum, j)
                self.assertEqual(fit.query(paths, minimum), price)
                if minimum:
                    self.assertGreater(fit.query(paths, minimum * Q(9999, 10000)), price)

    def test_two_sides(self):
        # A decreasing concave kink can arise when the preferred sign changes.
        cuts = [fit.Pair(0, 1, Q(6), Q(0), Q(2), False), fit.Pair(1, 2, Q(8), Q(-2), Q(0), True)]
        paths = {s: fit.frontier(cuts, s) for s in (1, -1)}
        self.assertEqual([fit.query(paths, Q(x)) for x in (0, 2, 4)], [3, 3, 2])
        self.assertEqual(fit.jump_threshold(cuts, 1, 1, limit=1)["status"], "lower_bound")
        self.assertEqual(fit.jump_threshold(cuts, -1, 1)["status"], "impossible")

    def test_original_lp(self):
        rng = Random(177)
        for _ in range(12):
            data = random_data(rng)
            rows, cuts, curv = api.data(data)
            for jump in (0, Q(4, 3), "free"):
                f = fit.analyze(cuts, curv, None if jump == "free" else Q(jump), 0, rows)
                self.assertEqual(Q(f[0]["amplitude"]["lower"]), independently(rows, [], jump))

    def test_every_loss(self):
        rng = Random(21)
        for _ in range(10):
            data = random_data(rng)
            rows, cuts, curv = api.data(data)
            for jump in (Q(1), None):
                for level in fit.analyze(cuts, curv, jump, 2, rows):
                    k = level["losses"]
                    pairs = []
                    triples = []
                    for bad in combinations(range(len(rows)), k):
                        ok = [c for c in cuts if {c.i, c.j}.isdisjoint(bad)]
                        pairs.append(
                            min(Q(fit.trace(ok, s, jump, 0)[frozenset()]["lower"]) for s in (-1, 1))
                        )
                        triples.append(
                            max(
                                (
                                    Q(w["lower"])
                                    for w in curv
                                    if set(w["witness"][0]).isdisjoint(bad)
                                ),
                                default=Q(0),
                            )
                        )
                    self.assertEqual(Q(level["amplitude"]["lower"]), min(pairs))
                    self.assertEqual(Q(level["curvature"]["lower"]), min(triples))

    def test_ordinal_loss(self):
        z = saved("missing")
        s = z["input"]
        _, cuts, ranks = api.data(s["data"])
        small = api.study(s | {"data": shrink(z, cuts, ranks)})
        for i in range(3):
            for k in ("amplitude", "curvature"):
                for v in ("lower", "removed"):
                    self.assertEqual(small["levels"][i][k][v], z["levels"][i][k][v])
        self.assertEqual(small["levels"][1]["amplitude"]["removed"], [9])
        self.assertEqual(small["levels"][1]["curvature"]["removed"], [11])

    def test_instrument_calibration(self):
        toy = local()["toy"]
        for j in (0, 5, 8, 10, 14, "free"):
            a = api.study(toy | {"jump": j})["levels"][0]["amplitude"]
            self.assertEqual(Q(a["lower"]), max(0, Q(10 - j, 2)) if j != "free" else 0)
            if j != "free" and j <= 10:
                self.assertEqual(Q(a["offsets"]["south"]) - Q(a["offsets"]["north"]), j)

    def test_reciprocal(self):
        data = local()["toy"]["data"]
        data["series"]["south"]["peak"] = [3, 3, -1, 1, 0, True]
        with self.assertRaises(ValueError):
            api.data(data)
        table = data | {"scale": {"base": 2, "unit": "1/4"}}
        rows, _, _ = api.data(table)
        self.assertEqual(rows[-1][3:5], (8, 8))
        self.assertEqual(
            api.study({"data": table, "jump": 0})["levels"][0]["amplitude"]["lower"], "2/3"
        )
        with self.assertRaises(ValueError):
            api.data(table | {"multiplier": 1})

    def test_no_cuts(self):
        z = api.study(
            {
                "data": {"pairs": [], "contrasts": []},
                "jump": "free",
                "losses": 2,
                "frontier": True,
                "law": limits(),
            }
        )
        self.assertEqual(z["status"], "unresolved")
        self.assertEqual(fit.query(z["frontier"], Q(4)), 0)

    def test_selective_calibration(self):
        z = saved("standard")
        strong = z["levels"][0]["models"]["mixPPP"]
        weak = z["levels"][0]["models"]["mixPNN"]
        self.assertEqual(z["calibration"][weak["amplitude_cap"]]["status"], "impossible")
        j = Q(z["calibration"][strong["amplitude_cap"]]["minimum"])
        self.assertTrue(Q("11.92526") < j < Q("11.92527"))
        self.assertEqual(fit.query(z["frontier"], j), Q(strong["amplitude_cap"]))


class PhysicsTests(unittest.TestCase):
    def test_contained_modes(self):
        # Ground truth: cos(2pi*t/4) cos(2pi*t/8), H off-diagonal 1.
        # Energy in these units is 5*pi^2/16, irrespective of phases.
        rng = Random(304)
        for _ in range(16):
            table = {}
            b = rng.randint(-4, 4)
            p, q = rng.random(), rng.random()
            for sensor, offset in (("first", -3), ("second", 2)):
                data = {}
                for t in rng.sample(range(50), 10):
                    y = (
                        math.cos(math.pi * t / 2 + p) * math.cos(math.pi * t / 4 + q)
                        + offset
                        + b * t
                    )
                    data[f"r{t}"] = [t, t, f"{y:.8f}", "1/100000000"]
                table[sensor] = data
            spec = {
                "data": {"series": table, "multiplier": 1},
                "jump": 5,
                "law": {"gain": "31/10", "fraction": 1, "period": 8},
            }
            r = api.study(spec)
            self.assertEqual(r["status"], "unresolved")
            m = r["levels"][0]
            self.assertLessEqual(Q(m["amplitude"]["lower"]), 1)
            self.assertLessEqual(Q(m["curvature"]["lower"]), Q(31, 10) * Q(5, 4))
            self.assertLessEqual(Q(m["models"]["law"]["period_lower"]), 8)

    def test_zero_energy(self):
        s = local()["toy"] | {"law": limits() | {"fraction": 0}}
        m = api.study(s)
        self.assertEqual(m["status"], "refuted")
        self.assertIn("HierarchyLaw.zero", hierarchy_lean.certificate(m))
        self.assertIsNone(m["levels"][0]["models"]["law"]["period_lower"])
        self.assertEqual(api.study(s | {"jump": 10})["status"], "unresolved")
        self.assertIsNone(api.evaluate(Q(0), Q(1), limits(), Q(0))["fraction_lower"])
        self.assertEqual(api.evaluate(Q(0), Q(1), limits(), Q(0))["status"], "refuted")

    def test_energy_formula(self):
        law = {"gain": 10, "fraction": 1, "period": 10}
        a = Q(10) ** 2 / (8 * PI**2)
        for b, expect in [(Q(0), 1), (Q(1), 1), (Q(5), 3), (Q(13), 5)]:
            for g in (1, 2, 5):
                result = api.evaluate(a * g, b, law | {"spread": g})
                self.assertEqual(Q(result["energy_lower"]), expect)
                self.assertEqual(Q(result["fraction_lower"]), Q(expect, 10))

    def test_leak_bisection(self):
        law = {"gain": 10, "fraction": 1, "period": 10, "leak": "1/4"}
        a = Q(10) ** 2 / (8 * PI**2)
        # r=4, E=2, B=17/4 at equality. E is larger than demand/spread.
        m = api.evaluate(a, Q(17, 4), law)
        self.assertTrue(2 - Q(1, 10**21) < Q(m["energy_lower"]) <= 2)
        self.assertEqual(api.evaluate(a, Q(17, 4), law | {"gain": 1})["status"], "refuted")
        self.assertEqual(api.evaluate(a, Q(17, 4), law | {"gain": 2})["status"], "unresolved")

    def test_rounding(self):
        for x in (Q(0), Q(2), Q(4), Q(5, 11), Q(123456789, 2567), Q(1, 10**60)):
            q = api.root(x)
            self.assertLessEqual(q * q, x)
            self.assertGreater((q + Q(1, 10**15)) ** 2, x)

    def test_held_boundaries(self):
        for key, state in (
            ("standard", "refuted"),
            ("free", "unresolved"),
            ("ten", "refuted"),
            ("twelve", "unresolved"),
            ("band", "refuted"),
            ("wider", "unresolved"),
            ("leak", "refuted"),
            ("broken", "unresolved"),
        ):
            self.assertEqual(saved(key)["status"], state)
        self.assertEqual(saved("free")["levels"][0]["models"]["mixPNP"]["status"], "refuted")
        self.assertEqual(saved("missing")["levels"][1]["status"], "unresolved")

    def test_reject_laws(self):
        for key, bad in (
            ("gain", 0),
            ("period", 0),
            ("fraction", "1.1"),
            ("gain", -3),
            ("period", False),
            ("spread", "0.9"),
            ("leak", 2),
            ("leak", -1),
            ("slack", 0),
        ):
            with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                api.study(local()["toy"] | {"law": limits() | {key: bad}})

    def test_reject_specs(self):
        a = local()["toy"]
        for v in (
            {"losses": 3},
            {"losses": True},
            {"extra": 0},
            {"jump": -4},
            {"frontier": "yes"},
            {"data": {"series": {}, "multiplier": 1}},
            {"data": a["data"] | {"multiplier": -1}},
        ):
            with self.subTest(v=v), self.assertRaises(ValueError):
                api.study(a | v)

    def test_bad_contrasts(self):
        row = [1, 2, "4", 2, 3, True]
        for data in (
            [row, row],
            [[1, 1, 0, 0, 0, False]],
            [[1, 2, 0, 5, 4, False]],
            [[0, 2, 0, 2, 3, 0]],
            [row[:3]],
            [[True, 2, 1, 0, 0, True]],
        ):
            with self.subTest(data=data), self.assertRaises(ValueError):
                api.study({"data": {"pairs": data, "contrasts": []}, "jump": "free"})

    def test_expressions(self):
        z = local()
        u = z["toy"] | z["weak"]
        v = u | {"jump": "4-4", "law": u["law"] | {"period": "2*5", "spread": "1+0", "leak": "1-1"}}
        self.assertEqual(
            hierarchy_lean.certificate(api.study(v)), hierarchy_lean.certificate(api.study(u))
        )


class RoundtripTests(unittest.TestCase):
    def test_results(self):
        q = workflow.run(FLOW)
        self.assertEqual(lab.encode(q), (ROOT / "reports/workflow/hierarchy.json").read_text())
        rows = q["results"]
        for name, m in rows.items():
            if m["format"] == api.FORMAT:
                self.assertEqual(m, saved(name))
        self.assertEqual(figure(rows), (REPORT / "frontier.svg").read_text())
        self.assertEqual(validate(rows), saved("controls"))

    def test_generator(self):
        r = workflow.run(FLOW)["results"]
        with self.assertRaises(ValueError):
            api.generate(r["laterData"], {"data": {}, "jump": 0})
        with self.assertRaises(ValueError):
            api.generate(r["families"], local()["toy"] | {"geometry": {}})
        with self.assertRaises(ValueError):
            api.observe(r["weak"], local()["weak"])

    def test_certificates(self):
        for name in PROOFS:
            self.assertEqual(
                hierarchy_lean.certificate(saved(name)), (EX / f"{name}.lean").read_text()
            )
        s = (EX / "standard.lean").read_text()
        for proof in ("exact HierarchyLaw.turn", "HierarchyLaw.pair env", "BudgetLaw.across"):
            self.assertIn(proof, s)

    def test_tamper(self):
        m = saved("standard")
        for key in ("format", "input", "levels", "status", "frontier", "calibration", "generator"):
            data = deepcopy(m)
            if key == "input":
                data[key]["law"]["period"] = 8000
            elif key == "levels":
                data[key][0]["amplitude"]["sides"]["positive"]["cover"][0]["support"][0][1] = "1"
            else:
                data[key] = "wrong"
            with self.assertRaises(ValueError):
                api.audit(data)

    def test_cli(self):
        self.assertIs(commands.engine("hierarchy"), api)
        self.assertTrue(commands.replay_one(REPORT / "standard.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            path = Path(d) / "toy.json"
            target = Path(d) / "weak.lean"
            self.assertEqual(api.main([str(EX / "toy.toml"), "--json", str(path)]), 0)
            self.assertEqual(
                api.main(
                    ["--resume", str(path), "--read", str(EX / "weak.toml"), "--emit", str(target)]
                ),
                0,
            )
            self.assertEqual(target.read_text(), (EX / "weak.lean").read_text())
            self.assertEqual(api.main(["--audit", str(path)]), 0)
            self.assertEqual(api.main(["--replay", str(path)]), 0)
