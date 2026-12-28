import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
from xml.etree import ElementTree

from physics_cas import commands, lab, virial, virial_lean, workflow
from physics_cas.evolve_model import compile_model
from physics_cas.mixing_bounds import rows
from physics_cas.mixing_cover import Row
from physics_cas.virial_model import well
from research.virial_checks import validate
from research.virial_figure import figure
from research.virial_inputs import EX, FLOW, OUT, ROOT, inputs, load


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def simple(x=0, y=7, z=0):
    return load("negative") | {
        "data": {"contrasts": [[0, 0, x, -1, "a"], [1, 0, y, 1, "a"], [2, 0, z, -1, "a"]]}
    }


def top(z):
    return z["plan"]["strongest"][0]


class Turns(unittest.TestCase):
    def test_extreme_times(self):
        seed = Random(8192)
        for _ in range(50):
            s = seed.choice([-1, 1])
            table = [
                Row(Q(i * 10), Q(seed.randint(0, 20), 5), Q(y), e, "t")
                for i, (e, y) in enumerate(
                    [(-s, seed.randint(-9, 9)), (s, 10 * s), (-s, seed.randint(-9, 9))]
                )
            ]
            ((indices, l, h, g, W),) = virial.triples(table)
            self.assertEqual(indices, (0, 1, 2))
            x, y, z = table
            values = {}
            for a, b, c in product(*[(v.t - v.width, v.t + v.width) for v in table]):
                t = (b - a) / (c - a)
                values[t] = s * (y.y - (1 - t) * x.y - t * z.y)
            self.assertEqual((l, h, g), (min(values), max(values), min(values.values())))
            self.assertGreaterEqual(W, 100)
            self.assertLessEqual(W, (20 + x.width + z.width) ** 2 / 4)

    def test_interior_spread(self):
        v = [Row(Q(i), Q(h), Q(e), e, "a") for i, h, e in [(0, 1, -1), (3, 1, 1), (7, 1, -1)]]
        ((_, _, _, _, W),) = virial.triples(v)
        self.assertEqual(W, Q(81, 4))

    def test_not_a_peak(self):
        z = virial.study(simple(8, 7, 0))
        self.assertEqual(top(z)["gap"], "3")
        self.assertEqual(virial.study(simple(0, 0, 2))["status"], "unresolved")

    def test_drift_and_sign(self):
        z = virial.study(simple())
        s = simple(-800, -810, -834)
        t = virial.study(s)
        self.assertEqual(top(t), top(z))
        for r in s["data"]["contrasts"]:
            r[3] *= -1
            r[2] *= -1
        y = top(virial.study(s))
        self.assertEqual(y, top(t) | {"sign": 1})

    def test_no_offset_across_groups(self):
        for i, k, x in ((1, 4, "b"), (0, 1, 1), (1, 3, -1)):
            s = simple()
            s["data"]["contrasts"][i][k] = x
            self.assertEqual(virial.study(s)["plan"]["turns"], 0)

    def test_mixed_sign_ceiling(self):
        limits = {0: (-7, 5), 1: (3, 9), 2: (-1, 4)}
        for s in (1, -1):
            for a, b in ((Q(1, 3), Q(4, 9)), (Q(1, 2), Q(1, 2))):
                exact = max(
                    s * (y - (1 - t) * x - t * z)
                    for x, y, z, t in product(*limits.values(), (a, b))
                )
                self.assertEqual(virial.ceiling(limits, (0, 1, 2), a, b, s), exact)

    def test_exposure(self):
        t = rows(load("negative")["data"])
        u = Q(1, 3)
        a, b, c = [x.width**2 for x in t[:3]]
        rate = Q(13)
        self.assertEqual(
            virial.exposure(t, (0, 1, 2), u, Q(2, 3), rate), rate * ((1 - u) * a + b + u * c)
        )

    def test_group_order(self):
        s = simple()
        s["data"]["contrasts"].reverse()
        self.assertEqual(top(virial.study(s))["rows"], [2, 1, 0])


class Force(unittest.TestCase):
    def test_quadratic_bound_is_sharp(self):
        # X=Y=t is a force-free solution. rho=2t², z=t²,
        # kinetic budget 2. |C(rho)|=2 on the evenly spaced triple.
        s = simple(0, 1, 0) | {
            "quadratic": {"response": 1, "energy": 2},
            "D": [1, 1],
            "charges": [["1/2", 0, 1, 0]],
        }
        for row in s["data"]["contrasts"]:
            row[3] *= -1
            row[2] *= -1
        d = virial.study(s)
        self.assertEqual(top(d)["minimum"], "1")
        self.assertEqual(top(d)["sign"], -1)
        # The example above has s>0, so its two contributions actually add.
        s["D"] = [-1, -1]
        # D=-1 gives signed Y=t², signed force C = +1.
        d = virial.study(s)
        self.assertEqual(top(d)["minimum"], "1")
        self.assertEqual(top(d)["sign"], 1)

    def test_rational_trigger(self):
        s = simple()
        z = virial.study(s)
        c = Q(top(z)["trigger"])
        self.assertEqual(virial.study(simple(y=str(c)))["status"], "unresolved")
        self.assertEqual(virial.study(simple(y=str(c + Q(1, 10**9))))["status"], "predicted")

    def test_open_at_equality(self):
        z = virial.study(simple())
        d = Q(top(z)["gravity_room"])
        for value, status in ((d, "unresolved"), (d - Q(1, 10**8), "refuted")):
            r = virial.observe(z, {"readings": [[i, str(-value), str(value)] for i in range(3)]})
            self.assertEqual(r["status"], status)

    def test_refutation_past_displayed_top_eight(self):
        s = simple()
        s["data"]["contrasts"] = [[u, 0, 0, -1, "a"] for u in range(-18, 1)] + [
            [1, 0, 7, 1, "a"],
            [2, 0, 0, -1, "a"],
        ]
        z = virial.study(s)
        self.assertEqual(z["plan"]["forced"], 19)
        self.assertEqual(len(z["plan"]["strongest"]), 8)
        self.assertFalse(any(0 in x["rows"] for x in z["plan"]["strongest"]))
        a = virial.observe(z, {"readings": [[i, 0, 0] for i in (0, 19, 20)]})
        self.assertEqual(a["status"], "refuted")
        self.assertEqual(a["plan"]["tested"], 1)
        self.assertIn("VirialLaw.transfer", virial_lean.certificate(a))

    def test_malformed_openings(self):
        z = virial.study(load("negative"))
        for row in [[0, 0, 1], [3, 0, 0], [2, 5, -1], [True, 0, 1], [1000, 0, 1]]:
            with self.assertRaises(ValueError):
                virial.observe(z, {"readings": [[0, 0, 1], [1, 0, 1], row]})
        with self.assertRaises(ValueError):
            virial.observe(virial.observe(z, load("tight")), load("loose"))

    def test_charges_and_energy(self):
        for change in (
            {"D": [-5, 5]},
            {"D": [7, 5]},
            {"D": [0, 5]},
            {"charges": [[1, 0, 1, -6]]},
            {"charges": [[1, -6, 1, 0]]},
            {"charges": [[0, 0, 1, 0]]},
            {"charges": []},
            {"quadratic": {"response": 1, "energy": 0}},
            {"exposure": "centroid"},
            {"region": [1, 2]},
            {"extra": False},
            {"exposure": "unknown"},
        ):
            with self.assertRaises(ValueError):
                virial.study(simple() | change)

    def test_direction_on_whole_box(self):
        for k in ("negative", "positive"):
            z = saved(k)
            d = z["direction"]
            for q, a, b, c in product(*zip(*z["input"]["charges"], strict=True)):
                q, a, b, c = map(Q, (q, a, b, c))
                for j in range(25):
                    D = d * (5 + Q(j, 12))
                    w = top(z)
                    margin = 2 * Q(w["gap"]) - abs(q * D - a) * Q(z["guard"]["energy"]) * Q(
                        w["spread"]
                    )
                    self.assertGreaterEqual(
                        abs(b * D - c) * margin / Q(z["guard"]["response"]), Q(w["minimum"])
                    )


class Spectra(unittest.TestCase):
    def test_nearly_singular(self):
        src = {
            "finite": {"modes": [[1, 1, 1], [1, 0, "1/1000000000"]], "budget": 1, "radius_sq": 20}
        }
        m = compile_model(src)
        self.assertEqual(well(m)["status"], "open")

    def test_spectrum_signs(self):
        s = load("demo")
        for modes in ([[1, 1, 1], [1, -1, 1], [0, 1, "-1/2"]], [[1, 1, 1]]):
            with self.assertRaises(ValueError):
                virial.study(s | {"finite": s["finite"] | {"modes": modes}})

    def test_regions(self):
        for a in ([0, 1], [-1, 2], [1], None, ""):
            with self.assertRaises(ValueError):
                virial.study(load("demo") | {"region": a})
        s = saved("heavy")
        self.assertNotIn("plan", s)
        self.assertEqual(s["guard"]["well"]["status"], "open")
        t = saved("limited")
        self.assertEqual(t["guard"]["well"]["status"], "assumed")
        self.assertEqual(s["input"] | {"region": ["21/100", 201]}, t["input"])

    def test_strip(self):
        s = saved("strip")["input"]
        for k in (
            {"upper": "1/1000000"},
            {"upper": "1/10"},
            {"D": [-8, -5]},
            {"D": [5, 7]},
            {"sector": s["sector"] | {"D": -5}},
        ):
            with self.assertRaises(ValueError):
                virial.study(s | k)
        with self.assertRaises(ValueError):
            virial.generate({"format": "physics-cas/vacuum/1"}, s)

    def test_motion_bounds(self):
        for key in ("strip", "mirror", "wide", "demo"):
            g = saved(key)["guard"]
            t = g["well"]
            self.assertGreater(Q(t["level"]) - Q(t["defect"]), Q(g["energy"]))
            self.assertGreaterEqual(Q(g["curvature"]), Q(g["energy"]))
        self.assertEqual(
            saved("strip")["guard"]["well"]["limits"],
            saved("mirror")["guard"]["well"]["limits"][::-1],
        )

    def test_clock_average(self):
        for k, alt in (("strip", "mean"), ("mirror", "reverse")):
            a, b = top(saved(k)), top(saved(alt))
            self.assertGreater(Q(b["exposure"]), 0)
            self.assertEqual(a["gap"], b["gap"])
            self.assertGreater(Q(a["minimum"]), Q(b["minimum"]))

    def test_static_cross_penalty(self):
        # A very long span and very large trigger force the static estimate.
        s = load("demo") | {
            "data": {
                "contrasts": [[0, 0, 0, -1, "a"], [200, 0, 2000, 1, "a"], [400, 0, 0, -1, "a"]]
            }
        }
        z = virial.study(s)
        self.assertEqual(Q(top(z)["cosine"]), 2 * Q(z["guard"]["product"]))
        self.assertIn("decide +kernel", virial_lean.certificate(z))


class Publication(unittest.TestCase):
    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/virial.json").read_text())
        for k in inputs():
            self.assertEqual(saved(k), z["results"][k])
        controls = validate(z["results"])
        self.assertEqual(controls, saved("controls"))
        svg = figure(controls)
        self.assertEqual(svg, (OUT / "sign.svg").read_text())
        self.assertNotIn("--12", svg)
        ElementTree.fromstring(svg)

    def test_proofs(self):
        for k in inputs():
            p = virial_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)

    def test_tampering(self):
        for k, field in (
            ("heavy", "well"),
            ("strip", "weighted_force"),
            ("demo", "product"),
            ("mean", "clock"),
        ):
            z = saved(k)
            z["guard"][field] = None
            with self.assertRaises(ValueError):
                virial_lean.certificate(z)
        z = saved("strip")
        top(z)["sign"] = 1
        with self.assertRaises(ValueError):
            virial.audit(z)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with redirect_stdout(io.StringIO()) as out:
            virial.summary(saved("strip"))
        self.assertIn("C(g) ≤ −0.0142161452", out.getvalue())
        self.assertNotIn(top(saved("strip"))["minimum"], out.getvalue())
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            p = Path(d) / "out.json"
            e = Path(d) / "test.lean"
            self.assertEqual(
                virial.main([str(EX / "negative.toml"), "--json", str(p), "--emit", str(e)]), 0
            )
            self.assertEqual(e.read_text(), (EX / "negative.lean").read_text())
            self.assertEqual(virial.main(["--resume", str(p), "--read", str(EX / "tight.toml")]), 0)
            self.assertEqual(virial.main(["--audit", str(p)]), 0)
