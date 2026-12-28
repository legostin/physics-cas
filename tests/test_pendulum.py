import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from xml.etree import ElementTree

from mpmath import mp

from physics_cas import commands, lab, pendulum, pendulum_lean, workflow
from physics_cas.holdout_wave import cover
from physics_cas.pendulum_model import prepare, tune
from physics_cas.pendulum_wave import Wave, radians
from research.pendulum_audit import source_check
from research.pendulum_checks import PROOFS, validate
from research.pendulum_figure import figure
from research.pendulum_inputs import (
    EX,
    FLOW,
    FROZEN,
    MATCH,
    NAMES,
    OUT,
    ROOT,
    SPLIT,
    demo,
    inputs,
    load,
)
from research.vacuum_audit import rat


def saved(key):
    return json.loads((OUT / f"{key}.json").read_text())


class Phase(unittest.TestCase):
    def test_radians(self):
        random = Random(93)
        with mp.workdps(92):
            for angle in [Q(0), Q("1e22"), Q("-1e-50")] + [
                Q(random.randint(-(10**11), 10**11), random.randint(1, 10**10)) for _ in range(60)
            ]:
                c, s, e = radians(angle)
                for a, b in [(c, mp.cos(rat(angle))), (s, mp.sin(rat(angle)))]:
                    self.assertLessEqual(abs(rat(a) - b), rat(e))

    def test_periodic(self):
        w = Wave.load(saved("demo")["orbit"]["reference"])
        self.assertEqual(Wave.load(w.record()), w)
        with mp.workdps(80):
            for t in (-3600, -234, 0, 1, 302, 3519):
                theta = 2 * mp.pi * t / rat(w.period)
                x = rat(w.amplitude[0]) * mp.cos(theta) + rat(w.amplitude[1]) * mp.sin(theta)
                y = rat(w.slow[0] + w.slow[1] * t)
                value = rat(w.offset + w.drift * t) + x * rat(w.radius) * mp.sin(y / rat(w.radius))
                v = w.point(w.reference + t)
                self.assertLessEqual(rat(v.low), value)
                self.assertLessEqual(value, rat(v.high))

    def test_cover(self):
        for k in ("earlysingle", "alldouble", "earlydualA"):
            w = Wave.load(saved(k)["orbit"]["reference"])
            b = cover(w, 58311, 58433, Q("0.001"))
            for i in range(101):
                self.assertTrue(b.outer.contains(w.point(58311 + Q(122 * i, 100))))

    def test_bad_wave(self):
        v = demo()["initial"]
        for r in (
            v | {"fast": [0, 0]},
            v | {"slow": [3]},
            v | {"reference": True},
            v | {"other": 1},
        ):
            with self.assertRaises(ValueError):
                Wave.parse(r, 31, 1)


class Calibration(unittest.TestCase):
    def test_physical_choices(self):
        for k in SPLIT:
            z = saved(k)
            n = z["dimension"]
            self.assertEqual(z["calibration"]["multiplicity"], {19: 230, 20: 252}[n])
            self.assertEqual(z["status"], "bounded")
            self.assertEqual(z["probe"]["status"], "possible" if k in MATCH else "miss")

    def test_bracket(self):
        for k in SPLIT:
            z = saved(k)["calibration"]
            a, b = map(Q, z["coarse"]["scale"])
            m = z["matched"]
            l, h = map(Q, m["scale"])
            self.assertTrue(a <= l <= h <= b)
            g, j = map(Q, m["coefficient"])
            p, q = map(Q, m["omega"])
            s = Q(m["shift"])
            self.assertLess(j * (l * l - s), p * p)
            self.assertGreater(g * (h * h - s), q * q)

    def test_phase_uniform(self):
        for k in SPLIT:
            o = saved(k)["orbit"]
            w = Wave.load(o["reference"])
            self.assertLessEqual(Q(o["energy"]), Q(o["phase_energy"]))
            self.assertLess(Q(o["phase_energy"]), Q(o["budget"]))
            self.assertGreaterEqual(
                Q(o["max_signal"]), w.radius * Q(o["amplitude"]) + Q(o["total_error"])
            )

    def test_short_or_long(self):
        z = saved("demo")
        self.assertEqual(pendulum.observe(z, {"horizon": 12000})["by"], "padding")
        with self.assertRaises(ValueError):
            pendulum.observe(z, {"horizon": 3})

    def test_balance(self):
        q = saved("linear")
        self.assertEqual(q["by"], "padding")
        self.assertEqual(Q(q["calibration"]["matched"]["shift"]), 0)
        z = pendulum.observe(q, {"padding": "1/200"})
        self.assertEqual(z["status"], "bounded")
        self.assertGreater(Q(z["orbit"]["fast_error"]), 3 * Q(saved("demo")["orbit"]["fast_error"]))

    def test_failure_reason(self):
        for k, reason in [("tight", "padding"), ("large", "energy"), ("away", "scale")]:
            z = pendulum.study(demo() | load(k))
            self.assertEqual((z["status"], z["by"]), ("open", reason))
            self.assertNotIn("probe", z)
            with self.assertRaises(ValueError):
                pendulum.observe(z, {"channels": {}})

    def test_model_class(self):
        w = prepare(demo())
        for s in (
            {"status": "bounded", "axis": None},
            {"status": "bounded", "axis": [1, 1]},
            {"status": "bounded", "axis": [0, 1], "d": 3},
            {"status": "shape"},
        ):
            self.assertEqual(tune(w, s), {"status": "open", "by": "shape"})

    def test_matter(self):
        t = saved("demo")["calibration"]
        z = saved("noMatter")["calibration"]
        self.assertEqual(t["matched"], z["matched"])
        self.assertEqual(z["forces"]["matter"], "0")
        for k in ("fast", "slow", "tail"):
            self.assertLess(Q(z["forces"][k]), Q(t["forces"][k]))

    def test_multiplicity(self):
        z = pendulum.study(demo() | {"multiplicity": 230, "momentum_ev": [510999, 510999]})
        self.assertEqual(z["status"], "bounded")
        a, b = map(Q, saved("demo")["calibration"]["matched"]["scale"])
        l, h = map(Q, z["calibration"]["matched"]["scale"])
        self.assertTrue(l < a < h < b)

    def test_invalid_data(self):
        for k, values in {
            "pick": [[], [1.1], [True], [9]],
            "multiplicity": [-1, 0, True, "photon", 10**10],
            "matter_ev": [-1, 10**11],
            "momentum_ev": [[1, 1], [1, 0], [-3, 5], [1, 2, 3], [0, 0]],
            "horizon": [False, -5],
            "period": [0, -1, "0"],
            "padding": [-1, 0],
            "balance": [0, "true"],
            "surprise": [True],
        }.items():
            for v in values:
                with self.subTest(k=k, v=v), self.assertRaises(ValueError):
                    prepare(demo() | {k: v})


class Checks(unittest.TestCase):
    def test_split(self):
        for name in NAMES:
            for tag, n in [("early", "94"), ("all", "102")]:
                z = saved(tag + name)["input"]
                for key in ("period", "pick", "initial"):
                    self.assertEqual(z[key], FROZEN[n]["cases"][name][key])
        self.assertGreater(
            min(Q(saved("early" + k)["input"]["initial"]["drift"]) for k in NAMES), Q("0.098")
        )

    def test_two_blocks(self):
        rows = source_check({k: saved(k) for k in SPLIT})
        for k in NAMES:
            t = rows["early" + k]
            self.assertEqual(t["early"]["inside"], 94)
            self.assertEqual(t["late"]["separated"], 8)
            self.assertGreater(Q(t["late"]["min_phase_excess"]), Q("26.56"))
        self.assertEqual(rows["allsingle"]["late"]["separated"], 0)
        self.assertEqual(rows["allsingle"]["late"]["violated"], 2)

    def test_tamper(self):
        for k, key in (
            ("orbit", "total_error"),
            ("calibration", "multiplicity"),
            ("probe", "status"),
            ("input", "padding"),
        ):
            r = saved("demo")
            r[k][key] = "0"
            with self.assertRaises(ValueError):
                pendulum.audit(r)

    def test_wrong_archive_binding(self):
        d = {k: saved(k) for k in SPLIT}
        d["earlydouble"] = d["alldouble"]
        with self.assertRaises(ValueError):
            source_check(d)

    def test_export(self):
        p = json.loads((ROOT / "reports/exposure/heavy.json").read_text())
        r = pendulum.generate(p, load("allsquare"))
        self.assertEqual(r, saved("allsquare"))
        with self.assertRaises(ValueError):
            pendulum.generate(r, load("allsquare"))
        with self.assertRaises(ValueError):
            pendulum.observe(r, demo())

    def test_no_cache_mutation(self):
        r = pendulum.study(demo())
        w = deepcopy(r)
        r["input"]["source"]["source"]["pick"][0] = 12
        r["calibration"]["matched"]["scale"][0] = 0
        self.assertEqual(pendulum.study(demo()), w)

    def test_receivers(self):
        for k in MATCH:
            z = saved(k)
            for m, v in z["channels"].items():
                self.assertEqual(v["status"], "possible")
                self.assertEqual(len(v["endpoints"]), 1 if m == "E3_E2" else 2)
                for b in v["endpoints"]:
                    self.assertLess(Q(b["constant"]["required"][1]), Q(b["fit"]["required"][0]))
                    self.assertLess(Q(b["fit"]["required"][1]), 2)

    def test_invalid_receivers(self):
        w = Wave.load(saved("demo")["orbit"]["reference"])
        row = load("alldouble")["channels"]["E3_Cs"]
        for t in (
            {},
            {"x": {"response": 0}},
            {"y": row | {"response": [-1, 1]}},
            {"x": row | {"response": [1, 1], "level": "fixed"}},
            {"": row},
            {"x": []},
            [],
        ):
            with self.assertRaises(ValueError):
                pendulum.transfer(w, t, 3600, Q("0.001"), Q(0))

    def test_mission(self):
        v = saved("controls")["gravity"]
        self.assertEqual(v["segments"], 19)
        self.assertLess(max(v["filtered_upper"].values()), int(v["limits"]["adam"]))
        self.assertLess(max(v["filtered_upper"][k] for k in MATCH), 4024)

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/pendulum.json").read_text())
        r = z["results"]
        meta = validate(r)
        self.assertEqual(meta, saved("controls"))
        svg = figure(r, meta)
        ElementTree.fromstring(svg)
        self.assertEqual(svg, (OUT / "plot.svg").read_text())
        for k in inputs():
            self.assertEqual(r[k], saved(k))

    def test_certificates(self):
        for k in PROOFS:
            p = pendulum_lean.certificate(saved(k))
            self.assertEqual(p, (EX / f"{k}.lean").read_text())
            self.assertIn("decide +kernel", p)
            self.assertNotIn("native_decide", p)
            self.assertNotIn("sorry", p)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "demo.json")["ok"])
        with tempfile.TemporaryDirectory() as d, redirect_stdout(io.StringIO()) as stream:
            j = Path(d) / "a.json"
            p = Path(d) / "a.lean"
            self.assertEqual(
                pendulum.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertIn("possible", stream.getvalue())
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(pendulum.main(["--audit", str(j)]), 0)
            self.assertEqual(
                pendulum.main(
                    ["--resume", str(OUT / "demo.json"), "--read", str(EX / "flat.toml")]
                ),
                0,
            )
            self.assertIn("miss", stream.getvalue())
