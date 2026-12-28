import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from mpmath import mp

from physics_cas import commands, evolve, evolve_lean, lab, workflow
from physics_cas.evolve_bounds import reference_matrix
from physics_cas.evolve_gravity import eta, gradient, state
from physics_cas.evolve_model import Box, compile_model, exp_box, root
from physics_cas.evolve_plan import GRID, contrast, forecasts
from physics_cas.mixing_wave import Wave
from research.evolve_checks import KEYS, PROOFS, validate
from research.evolve_figure import figure
from research.evolve_inputs import EX, FLOW, OUT, ROOT, load
from research.vacuum_audit import rat


def saved(key):
    return json.loads((OUT / f"{key}.json").read_text())


def finite_case(modes, **extras):
    spec = load("toy")
    spec["potential"]["finite"].update(modes=modes, **extras)
    return spec


class Spectrum(unittest.TestCase):
    def test_sqrt(self):
        for i, j in product(range(15), range(1, 10)):
            x = Q(i, j)
            u = root(x)
            self.assertLessEqual(u.lo**2, x)
            self.assertGreaterEqual(u.hi**2, x)
            self.assertLessEqual(u.hi - u.lo, Q(1, 10**35))
        with self.assertRaises(ValueError):
            root(Q(-1))

    def test_exponential_tail(self):
        with mp.workdps(80):
            for i in range(21):
                x = Q(i, 20)
                v = exp_box(x)
                self.assertLessEqual(rat(v.lo), mp.exp(rat(x)))
                self.assertGreaterEqual(rat(v.hi), mp.exp(rat(x)))

    def test_arbitrary_axes(self):
        random = Random(84)
        for _ in range(24):
            modes = [[1, 0, 1], [0, 1, 1], [random.randrange(-6, 7), 1, random.randrange(1, 7)]]
            r = evolve.study(finite_case(modes, radius_sq=10**12))
            z = r["orbit"]
            w = Wave.load(z["reference"])
            M = reference_matrix(w, z["swap"], Q(z["reference"]["tangent"]))
            for (lo, hi), c, d in zip(r["potential"]["matrix"], M, z["mass_error"], strict=True):
                self.assertEqual(lo, hi)
                self.assertLessEqual((c - Box(Q(lo), Q(hi))).absolute().hi, Q(d))
                self.assertLess(float(Q(d)), 1e-13)

    def test_signed(self):
        modes = [[1, 0, 2], [0, 1, 4], [1, 1, -1]]
        z = evolve.study(finite_case(modes))
        self.assertTrue(z["potential"]["signed"])
        self.assertEqual(z["potential"]["moments"], ["5", "1", "1", "1", "3"])
        self.assertEqual(z["status"], "bounded")
        self.assertIn("decide +kernel", evolve_lean.certificate(z))

    def test_singular_or_indefinite(self):
        for rows in (
            [[1, 1, 1]],
            [[1, 0, 1], [0, 1, -1]],
            [[1, 0, 1], [1, 1, -1], [0, 1, 1]],
            [],
            [[0, 0, 1]],
        ):
            with self.assertRaises(ValueError):
                compile_model(finite_case(rows)["potential"])

    def test_mode_errors(self):
        for extra in ({"radius_sq": 0}, {"budget": 0}, {"budget": False}, {"number": 2}):
            with self.assertRaises(ValueError):
                evolve.study(finite_case([[1, 0, 1], [0, 1, 1]], **extra))
        for k in ("slow", "fast", "tangent"):
            d = load("toy")
            d["initial"][k] = 5
            with self.assertRaises(ValueError):
                evolve.study(d)

    def test_quartic_correction(self):
        d = load("toy")
        for b, answer in ((4, "refuted"), (5, "unresolved"), (6, "bounded")):
            d["potential"]["finite"]["budget"] = b
            self.assertEqual(evolve.study(d)["status"], answer)
        z = evolve.study(load("coarse"))
        self.assertEqual(z["orbit"]["status"], "open")
        with self.assertRaises(ValueError):
            evolve.observe(z, load("record"))

    def test_same_scales(self):
        z = evolve.study(finite_case([[1, 0, 1], [0, 1, 1]]))
        r = z["orbit"]["reference"]
        self.assertEqual(r["slow"], r["fast"])
        self.assertEqual(r["tangent"], "0")
        self.assertFalse(z["orbit"]["swap"])

    def test_inherited_model(self):
        parent = json.loads((ROOT / "reports/vacuum/scan.json").read_text())
        self.assertEqual(evolve.generate(parent, load("base")), saved("base"))
        for field, value in (
            ("scale", "1/100"),
            ("height_ev", 0),
            ("D", 5),
            ("D", -4),
            ("scheme", [8, 1, 3]),
            ("response", 1),
            ("source", {}),
            ("G", 1),
        ):
            spec = load("base")
            spec["sector"][field] = value
            with self.assertRaises(ValueError):
                evolve.generate(parent, spec)

    def test_fixed_eigenfrequencies(self):
        z = saved("base")
        d = z["input"]
        p = d["potential"]["sector"]
        p["height_ev"] *= 2
        a, b = [Wave.load(r["orbit"]["reference"]) for r in (z, evolve.study(d))]
        self.assertLess(abs(a.fast - 4 * b.fast), Q("1e-18"))
        self.assertLess(abs(a.slow - 4 * b.slow), Q("1e-18"))
        self.assertEqual(a.m, b.m)


class Measurements(unittest.TestCase):
    def test_gravity(self):
        z = saved("toy")
        x, y = state(z, 0, 0)
        self.assertTrue(x.lo <= 1 <= x.hi and y.lo <= 0 <= y.hi)
        v = eta(z, 0, 0, 1, 1, 1)
        self.assertTrue(v.lo <= 1 <= v.hi)
        with self.assertRaises(ValueError):
            state(z, -5, 0)
        with self.assertRaises(ValueError):
            eta(z, 0, 0, 1, 1, 0)

    def test_periodic_gradient(self):
        for x, y in product(range(-5, 6), range(-5, 6)):
            a, b = gradient(Box(Q(x), Q(x)), Box(Q(y), Q(y)), Q(4))
            u = 2 * mp.sin(x / 2) * mp.cos(y / 2)
            v = 2 * mp.sin(y / 2) * mp.cos(x / 2)
            self.assertTrue(rat(a.lo) <= u <= rat(a.hi))
            self.assertTrue(rat(b.lo) <= v <= rat(b.hi))

    def test_domain(self):
        for edit in (
            {"rows": {"a": [-5, 0, 1, 1]}},
            {"level": "loose"},
            {"response": -1},
            {"gate": -1},
            {"level": "free", "response": 0},
        ):
            d = load("record")
            d["channels"]["readout"].update(edit)
            with self.assertRaises(ValueError):
                evolve.observe(saved("toy"), d)
        with self.assertRaises(ValueError):
            evolve.observe(saved("example"), load("record"))

    def test_decisions(self):
        for y, out in ((2, "refuted"), (1, "unresolved"), (0, "compatible")):
            d = load("record")
            d["channels"]["readout"]["rows"] = {"a": [0, 0, y, 1]}
            report = evolve.observe(saved("toy"), d)
            self.assertEqual(report["status"], out)
            self.assertIn("decide +kernel", evolve_lean.certificate(report))

    def test_shared_level(self):
        d = load("record")
        d["channels"]["readout"].update(
            level="free", response="-1/2", rows={"a": [0, 0, 2, 1], "b": [0, 0, 5, 1]}
        )
        z = evolve.observe(saved("toy"), d)
        self.assertEqual(z["status"], "refuted")
        self.assertEqual(z["channels"]["readout"]["constant"]["required"], ["3/2", "3/2"])
        with self.assertRaises(ValueError):
            evolve.join({"a": z}, {})

    def test_exposure(self):
        r = saved("base")
        plan = saved("forecast")["plan"]
        a, b, c = map(Q, plan["times"])
        h = int(b - a)
        v = forecasts(r, a, int(c - a) + 1, Q(1, 2))
        self.assertEqual(
            [str(Q(x, 2 * GRID)) for x in contrast(v, h, h)], plan["individual"]["base"]
        )
        instant = forecasts(r, a, len(v), 0)
        for (l, u), (x, y) in zip(v, instant, strict=True):
            self.assertTrue(l < x <= y < u)

    def test_label_sets(self):
        for groups in (
            {"affine": ["base", "high", "low"]},
            {"a": ["low", "low", "base"]},
            {"a": ["base"]},
        ):
            z = saved("forecast")["input"]
            z["calendar"]["families"] = groups
            with self.assertRaises(ValueError):
                evolve.study(z)
        for edit in ({"days": 2}, {"radius": "3/4"}, {"first": 0}, {"step": True}):
            z = saved("forecast")["input"]
            z["calendar"].update(edit)
            with self.assertRaises(ValueError):
                evolve.study(z)

    def test_no_separation(self):
        cal = {
            "first": -1,
            "days": 3,
            "step": 1,
            "radius": 0,
            "families": {"first": ["a"], "second": ["b"]},
        }
        z = evolve.join({"a": saved("toy"), "b": saved("toy")}, cal)
        self.assertEqual(z["status"], "overlap")
        self.assertEqual(z["plan"]["gap"], "0")

    def test_blind_opening(self):
        # Synthetic second differences, never used to select a plan.
        z = saved("forecast")
        t = z["plan"]["times"]
        for y, labels in ((0, ["affine"]), (-7, ["large"]), ("-4.76", ["light"]), (3, [])):
            obs = {
                "readings": {
                    "times": t,
                    "readings": [60, str(Q(70) + Q(y)), 80],
                    "errors": ["1/10"] * 3,
                }
            }
            v = evolve.observe(z, obs)
            self.assertEqual(v["plan"], z["plan"])
            self.assertEqual(v["consistent"], labels)
            self.assertEqual(v["status"], "compatible" if labels else "refuted")
            with self.assertRaises(ValueError):
                evolve.observe(v, obs)
        obs["readings"]["times"] = t[::-1]
        with self.assertRaises(ValueError):
            evolve.observe(z, obs)


class Publication(unittest.TestCase):
    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/evolve.json").read_text())
        for k in KEYS:
            self.assertEqual(flow["results"][k], saved(k))
        z = validate(flow["results"])
        self.assertEqual(z, saved("controls"))
        self.assertEqual(figure(z), (OUT / "prediction.svg").read_text())

    def test_proofs(self):
        for k in PROOFS:
            code = evolve_lean.certificate(saved(k))
            self.assertEqual(code, (EX / f"{k}.lean").read_text())
            self.assertNotIn("native_decide", code)
            self.assertNotIn("sorry", code)
            self.assertIn("decide +kernel", code)

    def test_mutations(self):
        for key, field, attr in (
            ("base", "orbit", "distance"),
            ("high", "potential", "moments"),
            ("low", "orbit", "energy"),
            ("baseClocks", "channels", "E3_Cs"),
            ("forecast", "plan", "times"),
        ):
            z = saved(key)
            z[field][attr] = 0
            with self.assertRaises(ValueError):
                evolve.audit(z)
            with self.assertRaises(ValueError):
                evolve_lean.certificate(z)

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "toy.json")["ok"])
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            f = Path(tmp) / "case.json"
            p = Path(tmp) / "proof.lean"
            z = Path(tmp) / "child.json"
            self.assertEqual(
                evolve.main([str(EX / "toy.toml"), "--json", str(f), "--emit", str(p)]), 0
            )
            self.assertEqual(json.loads(f.read_text()), saved("toy"))
            self.assertEqual(p.read_text(), (EX / "toy.lean").read_text())
            self.assertEqual(
                evolve.main(
                    ["--resume", str(f), "--read", str(EX / "record.toml"), "--json", str(z)]
                ),
                0,
            )
            self.assertEqual(evolve.main(["--replay", str(z)]), 0)
            self.assertEqual(evolve.main(["--audit", str(z)]), 0)
