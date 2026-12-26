import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import commands, mirror, mirror_lean, workflow
from physics_cas.mirror_bounds import Bounds, faces, interpolate
from physics_cas.mirror_design import optimal, plan, tune
from physics_cas.mirror_models import choices, generate, parse
from research.mirror_checks import FLOW, LEAN, ROOT, proof
from research.mirror_controls import controls, independent, raw_axis
from research.mirror_inputs import physics, toy, two_sources


def saved(key):
    return json.loads((ROOT / f"reports/mirror/{key}.json").read_text())


def flow():
    return json.loads((ROOT / "reports/workflow/mirror.json").read_text())


class MirrorTests(unittest.TestCase):
    def test_finite_lemma(self):
        for t in product((-1, 0, 1), repeat=3):
            v = -sum(t)
            for k, reps in choices(t).items():
                self.assertLessEqual(abs(k), min(12, 9 + v))
                if abs(k) == 1:
                    self.assertLessEqual(abs(v), 2)
                if k == -1:
                    self.assertLessEqual(v, 0)
                for rep in reps:
                    self.assertEqual(raw_axis(t, [rep]), (2 * v, [k]))

    def test_multiplicity(self):
        c, w = generate([1, 2, 3], [-1, 0, 1], "ylc")
        self.assertEqual(c, independent([1, 2, 3]))
        self.assertEqual(sum(c.values()), sum(192**k for k in (1, 2, 3)))
        self.assertEqual(len(c), 4310)
        for axis, a in w.items():
            v, e = raw_axis(a["tracks"], a["wrapping"].values())
            self.assertEqual(axis, (len(a["tracks"]), v, *e))

    def test_toy(self):
        r = mirror.study(toy())
        self.assertEqual((r["configurations"], r["profiles"], r["selected"]), (12, 6, 2))
        self.assertEqual(r["pairs"]["contrast"]["lower"], "2")
        self.assertTrue(r["pairs"]["contrast"]["attained"])

    def test_strict_limit(self):
        r = mirror.study(toy())
        for x, count in (("199/100", 0), ("2", 2)):
            after = mirror.observe(r, {"opened": {"minimum": 1, "limits": {"contrast": x}}})
            self.assertEqual(after["after"]["unresolved"], count)
            with self.assertRaises(ValueError):
                mirror.observe(after, {"opened": {"minimum": 1, "limits": {"contrast": x}}})

    def test_invisible(self):
        r = mirror.study(toy() | {"required": [], "select": ["p1_0_0"]})
        self.assertEqual(r["status"], "no_clock")
        self.assertIsNone(r["best"])
        self.assertEqual(r["silent"], ["p1_0_0"])

    def test_pure_shape(self):
        r = mirror.study(toy() | {"required": ["field"], "rules": [0]})
        self.assertEqual(r["selected"], 1)
        self.assertEqual(r["pairs"]["contrast"]["lower"], "0")

    def test_interpolation(self):
        p = parse(physics())
        self.assertEqual(interpolate(p, {k: Q(0) for k in p.parameters}), p.nominal)
        point = {"angle": Q(".001"), "strong": Q("-1/7"), "nuclear": Q(".034")}
        rows = interpolate(p, point)
        spec = physics()
        axis = (3, 4, 11, 4, 1)
        e = -(1 - Q(".231")) * 11 - Q(".231") * 4
        s = spec["bodies"]["Earth"]
        v = spec["parameters"]["nuclear"]["bodies"]["Earth"]
        body = (
            -(6 + point["strong"]) * (Q(s["qcd"]) + point["nuclear"] * Q(v["qcd"]))
            + Q(s["alpha"]) * e
            - 2
        )
        c = p.signals(axis, rows)
        self.assertEqual(c[-1], e / 3)
        self.assertEqual(c[p.source], body / 3)

    def test_source_difference(self):
        p = parse(two_sources())
        for row in p.corners:
            s, t = (row[p.bodies.index(k)] for k in ("Sun", "Earth"))
            self.assertEqual(row[p.source], tuple(a - b for a, b in zip(s, t, strict=True)))

    def test_faces(self):
        for j in range(4):
            cells = faces(j)
            self.assertEqual(len(cells), 3**j)
            self.assertEqual(
                sorted(pair for x in cells for pair in x), list(product(range(2**j), repeat=2))
            )

    def test_bernstein(self):
        d = physics()
        p = parse(d | {"sizes": [1, 2]})
        b = Bounds(p)
        locs = [
            {key: lo + f * (hi - lo) for key, (lo, hi) in p.parameters.items()}
            for f in [Q(0), Q(1, 7), Q(3, 4), Q(1)]
        ]
        for axis in p.axes[::9]:
            b.load(axis)
            for loc in locs:
                c = p.signals(axis, interpolate(p, loc))
                for key, (i, j) in p.pairs.items():
                    value, _ = b.bound(key)
                    self.assertGreaterEqual(
                        abs(2 * c[p.source] * (c[i] - c[j])), value * abs(c[-1])
                    )

    def test_crossing(self):
        s = toy()
        s["parameters"] = {"error": {"range": [-2, 2], "bodies": {"A": {"strength": 1}}}}
        row = mirror.study(s)["pairs"]["contrast"]
        self.assertEqual(row["lower"], "0")
        self.assertEqual(row["witness"]["parameters"], {"error": "-1"})
        self.assertEqual(row["cancellations_found"], 2)

    def test_coupled_zero(self):
        s = toy()
        # Clock and material contrast both vanish at the same interior point.
        s["parameters"] = {"error": {"range": [-2, 2], "slopes": {"strength": "field"}}}
        r = mirror.study(s)
        self.assertEqual(r["clock_zero_somewhere"], 2)
        row = r["pairs"]["contrast"]
        self.assertEqual(row["lower"], "0")
        self.assertFalse(row["attained"])
        self.assertNotIn("witness", row)

    def test_selection(self):
        with self.assertRaises(ValueError):
            parse(toy() | {"select": ["p1_0_0"]})
        s = toy() | {"select": ["p1_2_2"]}
        row = mirror.study(s)["pairs"]["contrast"]["witness"]
        self.assertEqual(row["profile"]["id"], "p1_2_2")

    def test_bad_inputs(self):
        for bad in (
            {"select": []},
            {"select": ["bogus"]},
            {"select": ["p1_2_2"] * 2},
            {"sizes": [0]},
            {"sizes": [1, 1]},
            {"sizes": [True]},
            {"sizes": [6], "sectors": list("abcd")},
            {"rules": [2]},
            {"sectors": ["volume"]},
            {"required": ["none"]},
            {"pairs": {}},
            {"pairs": {"x": ["A", "A"]}},
            {"variation": "absent"},
            {"slopes": {"strength": "field**2"}},
            {"source": ["A", "A"]},
            {"source": "unknown"},
            {"opened": {"minimum": 0, "limits": {"contrast": 1}}},
            {"opened": {"minimum": 1, "limits": {"contrast": -1}}},
            {"opened": {}},
            {"parameters": {"x": {"range": [0, 1], "bodies": {}, "slopes": {}}}},
            {"parameters": {"x": {"range": [1, 2], "slopes": {"strength": "field"}}}},
            {"parameters": {"x": {"range": [-1, 1], "bodies": {"A": {"missing": 1}}}}},
            {"parameters": {"x": {"range": [-1, 1], "slopes": {"strength": "unknown"}}}},
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                mirror.study(toy() | bad)

    def test_pair_design(self):
        rows = {"a": ((Q(1), Q(2)), Q(1), Q(1)), "b": ((Q(1), Q(1)), Q(-1), Q(1))}
        result = optimal(rows, Q(0))
        self.assertEqual(result[1][0], 0)
        self.assertEqual(result[2][0], 1)
        self.assertEqual(optimal(rows | {"b": rows["a"]}, Q(0))[2][0], 0)

    def test_zero_gap(self):
        c = {"x": (Q(1), Q(1), Q(0)), "y": (Q(1), Q(1), Q(0))}
        plan1 = plan(c, ["x", "y"], {k: {"single": ("x", "y", Q(1))} for k in c}, Q(1), Q(1))
        self.assertEqual(plan1["source_gap"], "0")
        self.assertTrue(all(row["lower"] == "0" for row in plan1["budgets"].values()))

    def test_tune(self):
        hits = tune({"equal": (Q(1), Q(-1), Q(0)), "opposite": (Q(1), Q(1), Q(0))}, 2)
        self.assertEqual(hits["equal"]["size"], 2)
        self.assertEqual(hits["equal"]["K"], "5")
        self.assertNotIn("opposite", hits)

    def test_fourth_pair(self):
        a, b = saved("survey"), saved("four")
        self.assertEqual(a["selected"], 2266)
        self.assertEqual(b["selected"], 15872)
        self.assertEqual(a["best"], "Be_Rh")
        self.assertEqual(b["best"], "Be_V")
        self.assertGreater(Q(a["pairs"]["Be_Rh"]["lower"]), Q("0.006748"))
        self.assertEqual(b["pairs"]["Be_Rh"]["lower"], "0")
        self.assertGreater(Q(b["pairs"]["Be_V"]["lower"]), Q("0.001064"))
        self.assertTrue(all(row["attained"] for x in (a, b) for row in x["pairs"].values()))

    def test_sixth_pair(self):
        self.assertEqual(saved("one")["status"], "unresolved")
        self.assertEqual(saved("difference")["status"], "refuted")
        self.assertTrue(all(r["lower"] == "0" for r in saved("earth")["pairs"].values()))
        data = saved("controls")
        self.assertEqual(data["first_at_fixed_matching"]["Earth"]["size"], 6)
        self.assertEqual(data["first_at_fixed_matching"]["Sun"]["size"], 6)
        equal = data["design"]["equal"]["budgets"]
        self.assertEqual(equal["2"]["pairs"]["Earth"], ["V_Ti"])
        self.assertGreater(Q(equal["4"]["lower"]), Q("0.0000227"))
        self.assertEqual(equal["4"]["pairs"]["Earth"], ["Be_V", "V_Pt"])

    def test_controls(self):
        self.assertEqual(controls(flow()["results"]), saved("controls"))

    def test_tampering(self):
        r = saved("toy")
        r["pairs"]["contrast"]["lower"] = "3"
        with self.assertRaises(ValueError):
            mirror_lean.certificate(r)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            out, lean = Path(tmp) / "r.json", Path(tmp) / "proof.lean"
            src = ROOT / "examples/mirror"
            self.assertEqual(
                mirror.main([str(src / "toy.toml"), "--json", str(out), "--emit", str(lean)]), 0
            )
            self.assertEqual(mirror.main(["--replay", str(out)]), 0)
            self.assertEqual(mirror.main(["--audit", str(out)]), 0)
            self.assertEqual(
                mirror.main(
                    [
                        "--resume",
                        str(ROOT / "reports/mirror/tuned.json"),
                        "--read",
                        str(src / "probe.toml"),
                    ]
                ),
                0,
            )
            self.assertTrue(commands.replay_one(out)["ok"])
            self.assertEqual(lean.read_bytes(), (src / "toy.lean").read_bytes())

    def test_certificates(self):
        results, extra = flow()["results"], saved("controls")
        for key in LEAN:
            with self.subTest(key=key):
                self.assertEqual(
                    proof(key, results, extra), (ROOT / f"examples/mirror/{key}.lean").read_text()
                )

    def test_workflow(self):
        self.assertEqual(workflow.run(FLOW), flow())
