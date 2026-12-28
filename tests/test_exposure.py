import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
from xml.etree import ElementTree

from physics_cas import commands, exposure, exposure_lean, lab, workflow
from physics_cas.exposure_gravity import coefficients, convert, coupled, gravity
from physics_cas.exposure_pair import pair_bounds
from physics_cas.exposure_regimes import choose, nth
from physics_cas.exposure_spectrum import absorb, estimates, frame, lengths
from physics_cas.mixing_cover import Row
from physics_cas.vacuum_series import Box
from research.exposure_checks import PROOFS, validate
from research.exposure_figure import figure
from research.exposure_inputs import EX, FLOW, GRAVITY, OUT, ROOT, THREE, demo
from research.radiative_inputs import TILT


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def sample(key, code):
    return next(row for row in saved(key)["rows"] if row["id"] == code)


class Estimates(unittest.TestCase):
    def test_outward_roots(self):
        for n in [1, 3, 4, 5, 8, 88]:
            for x in [Q(0), Q(7, 11), Q(2143) ** n, Q(1, 10**145), Q(10**78, 11)]:
                w = nth(x, n)
                self.assertLessEqual(w.lo**n, x)
                self.assertGreaterEqual(w.hi**n, x)
                self.assertLessEqual(w.hi - w.lo, Q(1, 10**36))
                if x == 2143**n:
                    self.assertEqual(w, Box(Q(2143), Q(2143)))

    def test_frame(self):
        self.assertEqual(frame([(4, 1, 2), (5, 3, 4)]), (4, 5, (1, 2)))
        self.assertEqual(frame([(3, 1, 2), (3, 2, 1)]), (3, 3, None))
        for rows in [
            [],
            [(3, 2, 0)],
            [(4, 1, 0), (4, 2, 0)],
            [(3, 1, 0), (4, 1, 0), (5, 0, 1)],
            [(5, 1, 0), (7, 1, 2)],
        ]:
            self.assertIsNone(frame(rows))

    def test_projection(self):
        for a, b in [(1, 2), (4, 0), (5, -7)]:
            for i, j in [(5, 0), (0, 3), (a, b), (-b, a)]:
                x, y = lengths((a, b), (i, j))
                self.assertLessEqual(x.lo**2 + y.lo**2, i * i + j * j)
                self.assertGreaterEqual(x.hi**2 + y.hi**2, i * i + j * j)

    def test_no_absorption(self):
        modes = [
            {"wave": [2, 0], "value": ["1", "2"]},
            {"wave": [0, 2], "value": ["1", "2"]},
            {"wave": [1, 2], "value": ["-1", "-1"]},
        ]
        self.assertIsNone(absorb(modes, (2, 0), 4, 5, Q(1, 200)))
        modes[2]["wave"] = [2, 2]
        self.assertIsNone(absorb(modes, (2, 0), 4, 5, Q(1, 200)))
        modes[1]["value"] = ["2", "2"]
        t = absorb(modes, (2, 0), 4, 5, Q(1, 200))
        self.assertEqual(t["positive"], ["39/40", "3/4", "0"])

    def test_payment(self):
        paid = 0
        for row in saved("fitminusscan0")["rows"]:
            s = row.get("spectrum", {})
            for i, j, m, sign, cost in s.get("absorbed", []):
                paid += 1
                modes = s["modes"]
                self.assertEqual(
                    modes[i]["wave"],
                    [m * a + sign * b for a, b in zip(s["axis"], modes[j]["wave"], strict=True)],
                )
                self.assertEqual(Q(cost), -Q(modes[i]["value"][0]))
                self.assertGreaterEqual(min(map(Q, s["positive"])), 0)
        self.assertEqual(paid, 6)

    def test_hard_soft_box(self):
        z = saved("demo")["rows"][0]
        s = z["spectrum"]
        self.assertEqual(s["axis"], [12, 0])
        self.assertEqual((s["d"], s["e"]), (3, 5))
        c = estimates(s, Q(1, 200), Q(1, 8), Q(5, 2), Q(1, 4))
        self.assertGreater(c["ky"], 0)
        self.assertIsNone(estimates(s, Q(1, 200), Q(1, 8), Q(7, 2), Q(1, 4)))

    def test_pair(self):
        rows = [
            t
            for t in saved("fitplusscan0")["rows"]
            if "spectrum" in t and not t["spectrum"]["axis"]
        ]
        self.assertEqual(len(rows), 5)
        self.assertEqual({t["spectrum"]["d"] for t in rows}, {3, 4, 5})
        for t in rows:
            c = pair_bounds(t["spectrum"], Q(1, 200))
            self.assertGreater(c["stiffness"], 0)
            self.assertGreaterEqual(c["max_eigen"], c["min_eigen"])
            t["spectrum"]["modes"][0]["value"][0] = "-1"
            self.assertIsNone(pair_bounds(t["spectrum"], Q(1, 200)))

    def test_tilt(self):
        t = sample("visible", TILT)
        self.assertEqual(t["status"], "excluded")
        self.assertGreater(Q(t["low"]["rate"]), 0)
        self.assertGreater(Q(t["high"]["rate"]), 0)
        self.assertEqual(sample("heavy", TILT)["status"], "open")

    def test_split(self):
        case = demo()
        r = exposure.study(case)["rows"][0]
        b = Q(r["partition"]["threshold"])
        _, t, _, _ = exposure.setup(case)
        x, y = map(Q, r["partition"]["cross"])
        self.assertLessEqual(x**5 * b * t.height * t.signal, t.energy)
        self.assertGreaterEqual(y**5 * b * t.height * t.signal, t.energy)
        self.assertTrue(all(Q(r[k]["witness"]["margin"]) > 0 for k in ("low", "high")))

    def test_slope(self):
        t = exposure.study(demo() | {"scale": [0, "1/10000000000"]})["rows"][0]
        self.assertEqual(t["low"]["status"], "slope")

    def test_exposure(self):
        rows = [Row(Q(t), Q(1, 4), Q(v), s, "A") for t, v, s in [(0, 0, -1), (1, 4, 1), (2, 0, -1)]]
        z = choose(rows, Q(1), Q(2))
        self.assertEqual(Q(z["gap"]), 4)
        self.assertEqual(Q(z["fast"]), 2)
        self.assertEqual(Q(z["slow"]), Q(25, 16))
        u = choose(rows, Q(1), Q(2), (Q(1, 8), Q(0)))
        self.assertEqual(Q(u["fast"]), 1)
        self.assertLess(abs(Q(u["slow"]) - Q(25, 24)), Q(1, 10**31))
        with self.assertRaises(ValueError):
            choose(rows[:2] + [replace(rows[2], group="B")], Q(1), Q(2))

    def test_zero_width(self):
        _, t, _, _ = exposure.setup(demo())
        rows = [replace(r, width=Q(0)) for r in t.rows]
        free = choose(rows, Q(5), Q(1, 800))
        self.assertEqual(free, choose(rows, Q(5), Q(1, 800), (Q(0), Q(0))))

    def test_uniform(self):
        t = saved("free")
        z = exposure.observe(t, {"kernel": "uniform"})
        self.assertEqual(t["status"], "open")
        self.assertEqual(z, saved("uniform"))
        self.assertEqual(z["status"], "excluded")
        self.assertLess(Q(z["rows"][0]["low"]["witness"]["upper"]), Q(15, 2))
        self.assertNotIn("boundary", t["rows"][0]["low"])

    def test_limits(self):
        x = saved("demo")
        cap = x["rows"][0]["limit"]
        fresh = exposure.observe(x, {"mass_ev": cap["upper_ev"]})
        self.assertEqual(fresh["status"], "excluded")
        t = fresh["rows"][0]
        for k, v in cap["proof"].items():
            self.assertEqual(v, t[k])
        self.assertEqual(exposure.observe(x, {"mass_ev": 350000})["status"], "open")

    def test_coarse(self):
        v = exposure.observe(saved("demo"), {"cut": 24, "stop": 7})
        self.assertEqual(v["status"], "open")
        self.assertEqual(v["rows"][0]["by"], "spectrum")
        self.assertEqual(v["gravity"]["dimensions"], {})


class Geometry(unittest.TestCase):
    def test_all_phases(self):
        t = saved("fitplusscan0")
        small = saved("small")
        self.assertEqual(t["counts"], {"excluded": 64})
        self.assertEqual(small["counts"], {"excluded": 16, "open": 48})
        self.assertEqual(small["gravity"], t["gravity"])
        self.assertEqual(saved("allLight")["counts"], {"excluded": 64})

    def test_weight(self):
        for row in saved("fitplusscan0")["rows"]:
            if "direction" not in row:
                continue
            q = row["direction"]
            f = Q(q["weight_min"])
            self.assertGreaterEqual(Q(q["penalty"]), Q(q["cap"]) * f)
            self.assertLess(20000000000**4, f * row["limit"]["upper_ev"] ** 4)
            self.assertLess(q["degree"], q["matter_order"])

    def test_scale_bridge(self):
        c = coefficients(GRAVITY, 10, Q(1, 200))
        self.assertTrue(59 * 10**53 < c < 60 * 10**53)
        self.assertEqual(
            convert(19, c, 7943000, 1), {"reduced_ev": 134564066, "conventional_ev": 709727833}
        )
        self.assertEqual(convert(19, c, 7943000, 230)["reduced_ev"], 39330436)
        self.assertEqual(coupled(20, c, Q(5325), 252), 1426)

    def test_no_false_global(self):
        r = saved("fitplusscan0")["rows"]
        n = r[0]["dimension"]
        del r[0]["limit"]
        self.assertNotIn(str(n), gravity(r, 10**54, 1)["dimensions"])
        self.assertFalse(
            any("graviton" in q for q in saved("fitminusscan0")["gravity"]["dimensions"].values())
        )

    def test_control_scope(self):
        t = demo()
        with self.assertRaises(ValueError):
            exposure.study(t | {"scope": "all"})
        with self.assertRaises(ValueError):
            exposure.study(t | {"source": t["source"] | {"scale": [0, "1/5000"]}, "scope": "all"})
        with self.assertRaises(ValueError):
            exposure.study(t | {"pick": [*THREE[:-1], True]})

    def test_invalid(self):
        t = demo()
        for bad in [
            {"mass_ev": 0},
            {"matter_ev": -1},
            {"kernel": "focus"},
            {"scale": [0, "1/100"]},
            {"scope": "all", "pick": THREE},
            {"cut": 19},
            {"stop": True},
            {"step_ev": 0},
            {"step_ev": True},
            {"gravity": 1},
            {"response": 1},
            {"scale": [0, 0]},
            {"other": 3},
        ]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                exposure.study(t | bad)
        with self.assertRaises(ValueError):
            exposure.generate(saved("demo"), t)
        with self.assertRaises(ValueError):
            exposure.observe(saved("demo"), {"source": {}})

    def test_cache_integrity(self):
        t = demo()
        z = exposure.study(t)
        z["rows"][0]["id"][0] = 0
        z["rows"][0]["spectrum"]["modes"].clear()
        self.assertEqual(exposure.study(t), saved("demo"))
        with self.assertRaises(ValueError):
            exposure.audit(z)

    def test_tamper(self):
        for mutate in [
            lambda r: r["rows"][0]["low"]["witness"].update(margin="0"),
            lambda r: r["gravity"]["dimensions"]["18"].update(upper_ev=1),
            lambda r: r["rows"][0]["spectrum"]["rest"].update(yy="0"),
            lambda r: r["rows"][0]["limit"]["proof"].update(status="open"),
        ]:
            z = saved("demo")
            mutate(z)
            with self.assertRaises(ValueError):
                exposure.audit(z)
            with self.assertRaises(ValueError):
                exposure_lean.certificate(z)

    def test_workflow(self):
        z = workflow.run(FLOW)
        self.assertEqual(lab.encode(z), (ROOT / "reports/workflow/exposure.json").read_text())
        r = z["results"]
        meta = validate(r)
        self.assertEqual(meta, saved("controls"))
        svg = figure(r, meta)
        ElementTree.fromstring(svg)
        self.assertEqual(svg, (OUT / "bounds.svg").read_text())
        for k in PROOFS:
            self.assertEqual(r[k], saved(k))

    def test_certificates(self):
        for k in PROOFS:
            p = exposure_lean.certificate(saved(k))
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
                exposure.main([str(EX / "demo.toml"), "--json", str(j), "--emit", str(p)]), 0
            )
            self.assertIn("351000", stream.getvalue())
            self.assertEqual(p.read_text(), (EX / "demo.lean").read_text())
            self.assertEqual(exposure.main(["--audit", str(j)]), 0)
            self.assertEqual(
                exposure.main(
                    ["--resume", str(OUT / "free.json"), "--read", str(EX / "uniform.toml")]
                ),
                0,
            )
