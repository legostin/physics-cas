import io
import json
import random
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import commands, origin, origin_lean, workflow
from physics_cas.coherence_fit import span
from physics_cas.origin_design import exclusive
from physics_cas.origin_fit import Curve, Cut, Window, compile_trial
from physics_cas.origin_levels import from_levels
from physics_cas.origin_models import generate, parse
from research.origin_checks import FLOW, LEAN, ROOT, table_proof
from research.origin_controls import controls, envelope, profiles
from research.origin_inputs import inputs, toy


def saved(k):
    return json.loads((ROOT / f"reports/origin/{k}.json").read_text())


def atom_report():
    return json.loads((ROOT / "reports/levels/combined.json").read_text())


def mixed(**opts):
    return toy() | {"overlap": ["0", "1"]} | opts


class OriginTests(unittest.TestCase):
    def test_multiplicities(self):
        count = {(g.n, *g.axis): g.count for g in generate(range(1, 7), "abc")}
        self.assertEqual(count, dict(profiles()))
        self.assertEqual(sum(count.values()), sum(16**i for i in range(1, 7)))
        self.assertEqual(len(count), 2339)

    def test_representatives(self):
        actions = list(generate([1, 2, 3, 4], "abc"))
        self.assertEqual(len(actions), len({g.label for g in actions}))
        for g in actions:
            rep = g.describe("abc")
            self.assertGreaterEqual(g.axis, tuple(-x for x in g.axis))
            self.assertEqual(sum(rep["profile"]), g.axis[0])
            self.assertEqual(
                tuple(sum(rep["profile"][j - 1] for j in v) for v in rep["one_wrapping"].values()),
                g.powers,
            )
            self.assertEqual(
                Q(rep["einstein_kinetic"]), rep["jordan_kinetic"] + Q(3 * g.axis[0] ** 2, 2)
            )

    def test_toy(self):
        basic = origin.study(toy())
        self.assertEqual(basic["labelled"], 4)
        self.assertEqual(basic["initial"]["roles"], {"silent": 1, "excluded": 1})
        r = origin.observe(basic, inputs()["shared"])["initial"]
        row = r["examples"]["d1m0_1"]
        self.assertEqual(row["masses"], {"Active": "-3/2", "Attractor": "-1/2", "Neutral": "-1/2"})
        self.assertEqual(row["curves"], {"fall": ["2/3", "2/3"], "rate": ["-2/3", "1/3"]})
        self.assertEqual(row["overlap"]["ends"], ["0", "1/2"])
        self.assertEqual(r["all"]["targets"]["rate"]["hull"], ["-2/7", "0"])

    def test_zero_only(self):
        s = mixed()
        s["observations"]["fall"]["band"] = [0, 0]
        self.assertEqual(origin.study(s)["initial"]["roles"], {"zero_only": 1, "silent": 1})

    def test_required(self):
        r = origin.study(mixed(required=["volume", "field"]))
        self.assertEqual(r["count"], 1)
        self.assertEqual(r["initial"]["linked"], r["initial"]["all"])
        self.assertEqual(r["initial"]["all"]["max"]["z"], "1/2")

    def test_formula(self):
        s = mixed(dimensions=[1, 2, 3])
        s["targets"]["delay"] = {"source": "Attractor", "reference": "Active", "delay": True}
        s["targets"]["contrast"] = {
            "source": "Attractor",
            "reference": "Active",
            "difference": ["Active", "Neutral"],
        }
        p = parse(s)
        for g in p.catalogue():
            t = compile_trial(p, g)
            for z in [Q(0), Q(3, 10), Q(1)]:
                if not all(c.accepts(z) for c in t.domain):
                    continue
                f = 4 * z * t.charges["Attractor"] / g.norm
                a, b = (1 + f * t.charges[k] for k in ("Active", "Neutral"))
                values = {
                    "delay": 2 / a - 2,
                    "contrast": (a - b) / a,
                    "fall": 2 * (a - b) / (a + b),
                    "rate": (b - a) / b,
                }
                self.assertEqual(values, {k: c.value(z) for k, c in t.curves.items()})

    def test_positive_for_holdout(self):
        s = mixed(required=["field"])
        s["bodies"]["Other"] = {"strength": "-7/2"}
        s["targets"]["rate"]["reference"] = "Other"
        result = origin.study(s)["initial"]["all"]
        self.assertEqual(result["max"]["z"], "1/2")
        self.assertFalse(result["max"]["attained"])
        self.assertEqual(result["targets"]["rate"]["union"], [span([None, 0], [False, True])])
        s["overlap"] = ["1/2", "1/2"]
        self.assertEqual(origin.study(s)["status"], "inconsistent")

    def test_extra_positivity(self):
        s = mixed(required=["field"], attractive={"Attractor": ["Other"]})
        s["bodies"]["Other"] = {"strength": "-7/2"}
        r = origin.study(s)["initial"]
        self.assertEqual(r["unit_rejections"]["positive"], 1)
        self.assertEqual(r["all"]["targets"]["rate"]["closed"], [False, True])

    def test_window(self):
        w = Window(Cut("l", Q(-1), Q(0)), Cut("h", Q(1), Q(1)))
        w.add(Cut("strict", Q(-1), Q(0), True))
        self.assertEqual(Curve(Q(0), Q(1)).image(w), span([0, 0], [True, True]))
        w.add(Cut("eq", Q(1), Q(0)))
        self.assertTrue(w.empty)
        w.add(Cut("bad", Q(0), Q(0), True))
        self.assertEqual(w.active(), ["bad"])

    def test_isolated_point(self):
        a = span([None, None], [False, False])
        b = span([None, 1], [False, False])
        c = span([1, None], [False, False])
        self.assertEqual(
            exclusive([("x", a), ("y", b), ("z", c)]), [("x", span([1, 1], [True, True]))]
        )
        self.assertEqual(exclusive([("x", a), ("y", a)]), [])

    def test_sweep(self):
        rng = random.Random(835)

        def members(rows, x):
            for name, p in rows:
                left, right = p["closed"]
                a, b = p["ends"]
                if (a is None or Q(a) < x or (left and Q(a) == x)) and (
                    b is None or x < Q(b) or (right and x == Q(b))
                ):
                    yield name

        for _ in range(65):
            rows = []
            for j in range(rng.randrange(2, 10)):
                a, b = sorted(rng.choices(range(-3, 4), k=2))
                flags = [bool(rng.randrange(2)) for _ in range(2)] if a != b else [True, True]
                rows.append((str(j), span([a, b], flags)))
            zones = exclusive(rows)
            for i in range(-8, 9):
                x = Q(i, 2)
                found = list(members(rows, x))
                self.assertEqual(list(members(zones, x)), found if len(found) == 1 else [])

    def test_synthetic(self):
        r = origin.study(mixed(simulate="rate"))
        self.assertEqual(
            r["simulation"], {"target": "rate", "model": "d1m0_1", "synthetic": ["-3/14", "-1/14"]}
        )
        self.assertEqual(r["after"]["retained"], 1)
        for change in (
            {"simulate": "rate"},
            inputs()["toy_signal"],
            {"select": ["d1m0_1"]},
            inputs()["shared"],
        ):
            with self.assertRaises(ValueError):
                origin.observe(r, change)
        with self.assertRaises(ValueError):
            origin.study(mixed(simulate="rate", required=["field"]))

    def test_open_once(self):
        r = origin.observe(origin.study(mixed()), inputs()["toy_signal"])
        self.assertEqual(r["after"]["linked"]["max"]["z"], "1/3")
        for data in (
            inputs()["toy_signal"],
            inputs()["shared"],
            {"simulate": "rate"},
            {"bogus": {}},
        ):
            with self.assertRaises(ValueError):
                origin.observe(r, data)

    def test_two_readings_share_z(self):
        s = mixed()
        s["targets"]["extra"] = {"source": "Attractor", "reference": "Neutral", "delay": True}
        r = origin.study(s)
        bad = {"opened": {"extra": [0, 0]}}
        self.assertEqual(origin.observe(r, bad)["status"], "retained")
        self.assertEqual(
            origin.observe(origin.observe(r, inputs()["toy_signal"]), bad)["status"], "refuted"
        )

    def test_domain(self):
        for bad in (
            {"dimensions": []},
            {"dimensions": [1, 1]},
            {"dimensions": [True]},
            {"dimensions": [13]},
            {"sectors": ["volume"]},
            {"sectors": ["field", "field"]},
            {"sectors": list("abcdef"), "dimensions": [10]},
            {"required": ["x"]},
            {"select": []},
            {"select": ["d0"]},
            {"select": ["d1m0_1"] * 2},
            {"slopes": {"strength": "1+field"}},
            {"slopes": {"strength": "volume*field"}},
            {"slopes": {"strength": "1/field"}},
            {"slopes": {"strength": "1.2*field"}},
            {"overlap": [0, 2]},
            {"overlap": [1, 0]},
            {"overlap": [0, True]},
            {"overlap": [0.3, 1]},
            {"bodies": {"a": {"bad": 1}}},
            {"observations": {}},
            {"targets": {}},
            {"targets": {"positive": toy()["targets"]["rate"]}},
            {"opened": {}},
            {"opened": {"fall": [0, 1]}},
            {"other": None},
            {"attractive": {"Attractor": ["x"]}},
            {"attractive": {"Missing": ["Active"]}},
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                origin.study(toy() | bad)

    def test_bad_tests(self):
        for row in (
            {"pair": ["Neutral", "Neutral"]},
            {"pair": ["Neutral", "Bad"]},
            {"delay": True},
            {"pair": ["Neutral", "Active"], "scale": 0},
            {"pair": ["Neutral", "Active"], "band": [0, 1]},
            {"reference": "Active", "delay": 1},
            {"reference": "Active", "variation": "x"},
            {"reference": "Active", "variation": "strength", "delay": True},
            {"reference": "Active", "difference": ["Neutral", "Neutral"]},
        ):
            with self.subTest(row=row), self.assertRaises(ValueError):
                origin.study(mixed(targets={"probe": {"source": "Attractor", **row}}))

    def test_from_levels(self):
        parent = atom_report()
        cfg = inputs()["atoms"]
        s = from_levels(parent, cfg)
        self.assertEqual(s, saved("unit")["input"])
        self.assertNotIn("rb_b", cfg["bodies"])
        self.assertIn("rb_upper", s["observations"])
        self.assertEqual(s["targets"]["rb_clock"]["difference"], ["line85", "line87"])
        self.assertEqual(s["targets"]["rb_hf85"]["pair"], ["Rb85", "rb_b"])
        m = {k: Q(v) for k, v in parent["input"]["states"].items()}
        for x in ("alpha", "qcd"):
            u, v, t = (Q(s["bodies"][k][x]) for k in ("Rb85", "rb_b", "line85"))
            self.assertEqual(m["b"] * v - m["a"] * u, (m["b"] - m["a"]) * t)

    def test_unobserved_upper_state(self):
        p = atom_report()
        d = p["input"]
        d["observations"] = {"r1": d["observations"]["r1"]}
        del d["opened"]
        del d["targets"]["upper"]
        del d["targets"]["hf87"]
        s = from_levels(p, inputs()["atoms"])
        self.assertEqual(s["attractive"], {"Earth": ["rb_d"]})
        self.assertIn(("Earth", "rb_d"), parse(s).attractive)

    def test_bad_mapping(self):
        for bad in (
            {"ground": {"a": "Rb85"}},
            {"ground": {"a": "Rb85", "b": "Rb87", "c": "Rb87"}},
            {"lines": {"h85": "line85"}},
            {"prefix": "?"},
            {"source": "unknown"},
        ):
            cfg = inputs()["atoms"]
            cfg["atoms"].update(bad)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                from_levels(atom_report(), cfg)

    def test_archive(self):
        unit = saved("unit")["initial"]
        self.assertEqual(unit["roles"], {"hidden": 12, "silent": 3, "excluded": 2324})
        self.assertEqual(unit["unit_rejections"]["ti_pt"], 2324)
        self.assertEqual(unit["distinct_curves"]["all"], 2329)
        self.assertEqual(saved("bare")["after"]["roles"], {"excluded": 2336, "silent": 3})
        r = saved("checked")["after"]
        self.assertEqual(r["retained"], 2339)
        self.assertEqual(r["families"]["linked"]["retained"], 1214)
        self.assertLess(Q(r["linked"]["max"]["z"]), Q("1.68e-12"))
        self.assertEqual(saved("refute")["status"], "refuted")

    def test_controls(self):
        data = json.loads((ROOT / "reports/workflow/origin.json").read_text())
        result = controls(data["results"])
        self.assertEqual(result, saved("controls"))
        self.assertEqual(
            [len(r["compatible"]) for r in result["sensitivity"]], [1, 9, 0, 1, 1, 1, 2]
        )

    def test_tampering(self):
        r = saved("toySignal")
        r["after"]["linked"]["max"]["z"] = "1/4"
        with self.assertRaises(ValueError):
            origin_lean.certificate(r)

    def test_certificates(self):
        for key in LEAN:
            with self.subTest(key=key):
                proof = (
                    table_proof(envelope())
                    if key == "envelope"
                    else origin_lean.certificate(saved(key))
                )
                self.assertEqual(proof, (ROOT / f"examples/origin/{key}.lean").read_text())

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            out = Path(tmp) / "saved.json"
            lean = Path(tmp) / "proof.lean"
            src = ROOT / "examples/origin"
            self.assertEqual(
                origin.main([str(src / "toy.toml"), "--json", str(out), "--emit", str(lean)]), 0
            )
            self.assertEqual(
                origin.main(["--resume", str(out), "--read", str(src / "shared.toml")]), 0
            )
            self.assertEqual(origin.main(["--audit", str(out)]), 0)
            self.assertEqual(origin.main(["--replay", str(out)]), 0)
            self.assertEqual(lean.read_text(), origin_lean.certificate(saved("toy")))
            self.assertTrue(commands.replay_one(out)["ok"])

    def test_workflow(self):
        self.assertEqual(
            workflow.run(FLOW), json.loads((ROOT / "reports/workflow/origin.json").read_text())
        )
