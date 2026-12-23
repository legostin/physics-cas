"""Unlabelled maps, mode reconstruction and reproducible spectral controls."""

import copy
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import commands, duality, duality_lean, workflow
from physics_cas.duality_family import L, N, recover, t
from physics_cas.duality_maps import x
from physics_cas.duality_modes import patch
from research.duality_checks import LEAN, ROOT, identities, read


def raw(p, u, q, v):
    return duality.study(
        {"source": {"speed": p, "potential": u}, "target": {"speed": q, "potential": v}}
    )


class MapTests(unittest.TestCase):
    def test_blind(self):
        r = duality.study(read("blind"))
        self.assertEqual((r["scope"], r["status"]), ("smooth_local", "equivalent"))
        for side in r["rigidity"].values():
            self.assertEqual(side["degrees"], [6, 9])
            self.assertEqual(side["reduction"]["degree"], 17)
            self.assertEqual(side["divisor"], 1)
        self.assertEqual(r["gcd"], "a + 35/11")
        self.assertEqual(r["maps"][0]["scale"], "-11/175")

    def test_negative(self):
        r = duality.study(read("negative"))
        self.assertEqual((r["status"], r["gcd"], r["maps"]), ("excluded", "1", []))
        self.assertIn("linear_combination", duality_lean.certificate(r))

    def test_both_directions(self):
        data = read("nonlinear")
        for rev in (False, True):
            if rev:
                data["source"], data["target"] = data["target"], data["source"]
            r = duality.study(data)
            self.assertEqual(r["direction"], "inverse" if rev else "forward")
            self.assertEqual(r["scope"], "smooth_local")
            self.assertEqual({v["map"] for v in r["maps"]}, {"x**2", "-x**2 - 1"})
            self.assertIn("claim1", duality_lean.certificate(r))

    def test_affine_translations(self):
        r = raw("1", "(x-3)^3", "2", "(x+1)^3")
        self.assertEqual(r["degree"], 1)
        self.assertEqual(r["status"], "equivalent")
        self.assertEqual(r["gcd"], "a**5 - 4")
        self.assertEqual(len(r["maps"]), 1)

    def test_speed_degree(self):
        # Matching the potential by a nonlinear map would violate constant speed.
        for f in (x**3 - 2 * x + 3, 2 * x**4 + 3 * x - 5, x**5 + x + 1):
            r = raw("1", str(f), "1", "x")
            self.assertEqual((r["status"], r["obstruction"]), ("excluded", "speed_degree"))

    def test_nonlinear_generated(self):
        for k in (2, 3, 4, 5):
            f = 2 * (x - 1) ** k + 3
            u = sp.expand(9 * (f**2 + f))
            p = sp.expand(3 * (f - 3) * (f + 1) / f.diff(x)).cancel()
            r = raw(str(p), str(u), "(x-3)*(x+1)", "x^2+x")
            self.assertIn(("2", "3"), [(m["a"], m["scale"]) for m in r["maps"]])

    def test_unresolved_when_smooth_inverse_may_exist(self):
        r = raw("x", "x^2", "x", "x^4")
        self.assertEqual((r["scope"], r["status"]), ("polynomial", "unresolved"))
        self.assertEqual(r["obstruction"], "potential_degree")

    def test_family_of_scales(self):
        r = raw("x^2", "x^2", "x^2", "x^2")
        self.assertEqual(r["maps"][0]["a"], "all_nonzero")
        self.assertEqual(r["maps"][0]["scale"], "1/a")

    def test_real_isolation(self):
        r = raw("x", "2*x^2", "x", "x^2")
        self.assertEqual(len(r["maps"]), 2)
        for m in r["maps"]:
            l, u = map(Q, m["interval"])
            self.assertLess((l * l - 2) * (u * u - 2), 0)
            self.assertLessEqual(u - l, Q(1, 10**10))
        self.assertEqual(raw("x", "-2*x^2", "x", "x^2")["maps"], [])
        with self.assertRaises(ValueError):
            duality_lean.certificate(r)

    def test_bad_operators(self):
        for k in ("x/x", "a", "1", "0", "x**15", "(x^9)^3", "x.__class__", 1):
            with self.subTest(k=k), self.assertRaises(ValueError):
                raw("1", k, "x", "x")
        for key in ("0", "z", "x^-2"):
            with self.assertRaises(ValueError):
                raw(key, "x", "1", "x")

    def test_tamper(self):
        for field in ("maps", "rigidity", "status", "constraints"):
            r = duality.study(read("blind"))
            r[field] = []
            with self.assertRaises(ValueError):
                duality.audit(r)


class ModeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = duality.study(read("modes"))

    def test_identification(self):
        recovery = self.report["recovery"]
        self.assertEqual(recovery["selected"], {"c": 4, "h": 6, "b": 2, "g": 4, "d": 1})
        self.assertEqual(recovery["integer_division"], ["4", "4*b - 5", "9"])
        self.assertIn("216", recovery["fourth_difference"])
        self.assertEqual(identities()["ladder_only"]["law"]["c"], 10)
        self.assertIn("Duality.identify", duality_lean.LEMMAS)

    def test_angular_selection(self):
        rule = recover()[1]
        for i in range(1, 15):
            for j in range(1, 15):
                f = sp.Poly(rule.subs({L: i * (i + 1), N: j * (j + 1)}), t)
                self.assertEqual(
                    f.count_roots(0, sp.oo) - int(f.nth(0) == 0), int(i > 1) + int(j > 1)
                )
                self.assertEqual(f.eval(1) == 0, abs(i - j) == 1)

    def test_modes(self):
        self.assertEqual(self.report["count"], 9)
        self.assertEqual(self.report["rational"], 7)
        groups = self.report["pairs"]
        self.assertEqual(groups["1_1"], [])
        self.assertEqual([r["t"] for r in groups["2_3"]], ["1", "5"])
        self.assertEqual([r["t"] for r in groups["6_14"]], ["4", "13/2"])
        self.assertEqual(groups["2_1"][0]["target"]["branch"], "E")
        for group in groups.values():
            for pair in group:
                self.assertNotEqual(pair["source"]["branch"], pair["target"]["branch"])

    def test_reverse_patch(self):
        p = self.report["pairs"]["2_3"][1]
        r = self.report["pairs"]["3_2"][0]
        self.assertEqual(p["source"], r["target"])
        self.assertEqual(p["target"], r["source"])
        for key in ("t", "slope", "signed_scale"):
            self.assertEqual(Q(p[key]) * Q(r[key]), 1)

    def test_arbitrary_position(self):
        for position in ("1/10", "9/10"):
            pair = duality.study({"pairs": [[2, 3]], "position": position})["pairs"]["2_3"][1]
            self.assertEqual(pair["signed_scale"], "-11/175")
            self.assertNotEqual(
                pair["source"]["lambda"], self.report["pairs"]["2_3"][1]["source"]["lambda"]
            )
        with self.assertRaises(ValueError):
            patch(sp.Integer(1), sp.Integer(1), sp.Integer(1))

    def test_invalid_selections(self):
        for pairs in ([], [[True, 3]], [[3]], [[0, 1]], [[1, 1], [1, 1]], [[501, 1]]):
            with self.assertRaises(ValueError):
                duality.study({"pairs": pairs})
        for pos in ("-2", "1", "0", "0.1/2", 1):
            with self.assertRaises(ValueError):
                duality.study({"pairs": [[2, 3]], "position": pos})

    def test_probe(self):
        r = duality.observe(self.report, read("probe"))
        a, b = r["probe"]["resonances"]
        self.assertEqual(a["source"], b["source"])
        self.assertEqual(a["target"], b["target"])
        for u, v in zip(b["source"], b["target"], strict=True):
            self.assertAlmostEqual(float(u), float(v) * 11 / 175, places=15)
        row = r["probe"]["scattering"][1]
        self.assertEqual(row["source_probability"], row["target_probability"])
        self.assertLess(float(row["unscaled_probability"]), 1e-11)
        self.assertNotIn("probe", self.report)
        with self.assertRaises(ValueError):
            duality.observe(r, read("probe"))

    def test_probe_requires_rational_pair(self):
        data = read("probe")
        data["probe"]["pairs"] = [2, 2]
        with self.assertRaisesRegex(ValueError, "рациональных"):
            duality.observe(self.report, data)

    def test_cli_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "run.json"
            file.write_text(json.dumps(self.report))
            self.assertTrue(commands.replay_one(file)["ok"])
            r = copy.deepcopy(self.report)
            r["pairs"]["2_3"][0]["source"]["lambda"] = "0"
            file.write_text(json.dumps(r))
            self.assertFalse(commands.replay_one(file)["ok"])

    def test_workflow(self):
        r = workflow.run(ROOT / "examples/workflow/duality.toml", through="predictions")
        geo = r["results"]["predictions"]["geometry"]
        self.assertEqual(geo["components"], 21)
        self.assertIn("external", geo["perturbations"])
        self.assertEqual(r["results"]["predictions"]["pairs"], self.report["pairs"])

    def test_certificates_current(self):
        for k in LEAN:
            r = self.report if k == "modes" else duality.study(read(k))
            self.assertEqual(
                duality_lean.certificate(r), (ROOT / f"examples/duality/{k}.lean").read_text()
            )
