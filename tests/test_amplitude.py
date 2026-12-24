"""On-shell synthesis, invisible interactions, inverse products and robust observations."""

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import amplitude, amplitude_lean, commands, resilient, workflow
from physics_cas.amplitude_search import S, U, atoms
from physics_cas.amplitude_ward import A, B, C, D, W, residues
from research.amplitude_checks import LEAN, ROOT, com, designs, kinematics, ranks

EX = ROOT / "examples/amplitude"
DATA = ROOT / "reports/amplitude"


def saved(name):
    return json.loads((DATA / (name + ".json")).read_text())


def copy(gravity, *masses, mixed=True):
    return amplitude.study({"gravity": gravity, "masses2": list(masses), "mixed": mixed})


class Ward(unittest.TestCase):
    def test_raw_solution(self):
        q = residues(1, 1, 0)
        self.assertEqual(len(q.vectors), 1)
        n = q.polynomials()[0]
        self.assertEqual(sp.expand(n - U * A * (C + D) - S * (A + B) * C + S * U * W), 0)
        self.assertEqual(n, list(atoms().values())[-1])

    def test_minimal_pole(self):
        for j in range(1, 4):
            for h in range(j + 1):
                r = amplitude.study({"spin": [j, h], "pole_cap": 3})
                self.assertEqual(r["pole"], j - 1)
                self.assertTrue(all(x["obstruction"] for x in r["trials"][:-1]))

    def test_incompatible_cubic_residues(self):
        r = amplitude.study({"spin": [2, 1], "ratio": "3/2"})
        self.assertEqual(r["status"], "excluded")
        # Relax the simple-pole hypothesis and a completion exists.
        s = amplitude.study(r["input"] | {"pole_cap": 2})
        self.assertEqual(s["pole"], 2)
        self.assertEqual(
            amplitude.study({"spin": [1, 1], "ratio": "-1", "pole_cap": 2})["status"], "excluded"
        )

    def test_crossing(self):
        ordered = amplitude.study({"spin": [1, 1], "bose": False, "contact_layers": 2})
        self.assertEqual(len(ordered["basis"]), len(saved("photon")["basis"]) + 1)

    def test_independent_ward_rank(self):
        self.assertEqual(ranks(2, 2, 1), (48, 47, 47))
        n, r, aug = ranks(2, 1, 0)
        self.assertEqual((n, r + 1), (18, aug))

    def test_negative_certificate(self):
        for item in saved("higher")["trials"]:
            values = {}
            target = Q(0)
            for _, _, w, row, b in item["obstruction"]:
                for i, v in row:
                    values[i] = values.get(i, 0) + Q(w) * v
                target += Q(w) * Q(b)
            self.assertFalse(any(values.values()))
            self.assertEqual(target, 1)

    def test_projection(self):
        r = saved("gravity")
        self.assertEqual(
            r["four_dimensional"]["shadows"], {"local1_1": {"local0_0": "1/2", "local1_1": "1"}}
        )
        self.assertEqual(saved("planes")["four_dimensional"]["shadows"], {})
        m = amplitude.study(r["input"] | {"masses2": ["0"]})
        self.assertEqual(m["four_dimensional"]["relations"], {"local1_1": {}})

    def test_general_interpolation_threshold(self):
        for h in range(1, 4):
            for n in range(1, h + 1):
                r = amplitude.study(
                    {
                        "spin": [h, h],
                        "pole_cap": 2,
                        "contact_layers": h,
                        "masses2": [str(i) for i in range(n)],
                    }
                )
                self.assertEqual(bool(r["four_dimensional"]["shadows"]), n < h)

    def test_kinematics(self):
        for m in ("0", "1", "10"):
            for sign in (-1, 1):
                q, z = "4", "2/3"
                s, u, t, f, _k, g = com(m, q, z, sign)
                r = amplitude.observe(
                    amplitude.study({"spin": [2, 2], "masses2": [m]}),
                    {"probes": {"x": [q, z, sign]}},
                )
                row = r["probes"]["x"]
                self.assertEqual([Q(row[j]) for j in ["s", "u", "t", "base"]], [s, u, t, g])
                self.assertEqual(Q(row["row"][0]), f * f / t)
                with self.assertRaises(ValueError):
                    amplitude.observe(r, {"probes": {"x": [q, z, sign]}})

    def test_malformed(self):
        for patch in [
            {"spin": [1, 2]},
            {"spin": [0, 0]},
            {"spin": [True, 0]},
            {"bose": 1},
            {"pole_cap": -1},
            {"contact_layers": 5},
            {"masses2": ["1", "1.0"]},
            {"masses2": ["-1"]},
            {"probes": {"x": ["1", "1", 0]}},
            {"probes": {"x": ["1", "0", 1]}},
            {"probes": {"x": ["1", "1", 1, 2]}},
            {"masses2": ["1"], "probes": {"x": ["1", "1", 1]}},
        ]:
            with self.assertRaises(ValueError):
                amplitude.study({"spin": [2, 2]} | patch)


class Products(unittest.TestCase):
    def test_universal_square(self):
        r = copy({"FK": "2", "FF": "s*u*(s+u)"})
        self.assertEqual(r["status"], "square")
        self.assertEqual(r["witness"], [{"g": "0", "f": "s + u"}] * 2)

    def test_pair_without_square(self):
        r = copy({"FK": "3", "FF": "2*s*u*(s+u)"})
        self.assertEqual(r["status"], "pair")
        self.assertEqual(r["residual"], ["0"] * 3)

    def test_projection_can_hide_obstruction(self):
        for m in ("1", "2", "3/7"):
            a = amplitude.study({"spin": [2, 2], "contact_layers": 2, "masses2": [m]})
            for scale in ("-1", "1", "1/2"):
                r = amplitude.observe(a, {"shadow": "local1_1", "scale": scale})
                self.assertEqual(r["status"], "square")
                self.assertEqual(amplitude.observe(r, {"masses2": ["0"]})["status"], "excluded")
                self.assertEqual(copy(r["input"]["gravity"])["status"], "excluded")
                self.assertEqual(copy(r["input"]["gravity"], "4")["status"], "pair")

    def test_normalized_factors(self):
        for m in ([], ["1"], ["1", "2"], ["0"]):
            self.assertEqual(copy({}, *m)["status"], "square")
        self.assertEqual(copy({"FF": "1"}, "1")["status"], "pair")
        self.assertEqual(copy({"FF": "1"}, "0")["status"], "excluded")
        self.assertEqual(copy({"FF": "1"})["status"], "excluded")

    def test_hidden_pole(self):
        self.assertEqual(copy({"pole": "1"}, "1")["status"], "excluded")
        self.assertEqual(copy({"pole": "1"}, "1", mixed=False)["status"], "pair")
        self.assertEqual(copy({"pole": "1"}, mixed=False)["status"], "excluded")

    def test_massless_unit(self):
        self.assertEqual(copy({"FF": "4*s*u*(s+u)"}, "0")["status"], "square")
        self.assertEqual(copy({"FF": "2*s*u*(s+u)"}, "0")["status"], "pair")
        self.assertEqual(copy({"FF": "-s*u*(s+u)"}, "0")["status"], "pair")
        self.assertEqual(copy({"FF": "s*u"}, "0")["status"], "excluded")
        self.assertEqual(copy({"FF": "s*u"}, "0", mixed=False)["status"], "pair")

    def test_factor_content(self):
        # Both K coefficients have nonconstant common scalar content.
        r = copy({"KK": "2+s*u*(s+u)", "FK": "2*(1+s*u*(s+u))", "FF": "s*u*(s+u)"})
        self.assertEqual(r["status"], "square")

    def test_bad_transfer(self):
        for raw in (
            {"FK": "s"},
            {"KK": "1/(s+u)"},
            {"FF": "s^12+u^12"},
            {"KK": "unknown"},
            {"wrong": "0"},
        ):
            with self.assertRaises(ValueError):
                copy(raw)
        with self.assertRaises(ValueError):
            amplitude.observe(saved("mixed"), {"weights": {}})
        with self.assertRaises(ValueError):
            amplitude.observe(saved("gravity"), {"shadow": "local0_0"})
        with self.assertRaises(ValueError):
            amplitude.observe(saved("single"), {"masses2": ["1"]})


class Experiments(unittest.TestCase):
    def test_independent_measurements(self):
        runs = {n: saved(n) for n in ("planes", "plan", "opened", "gravity")}
        self.assertEqual(len(kinematics(runs)), 8)
        self.assertEqual(designs(runs)["successful"], 4)

    def test_transfer(self):
        plan = saved("plan")
        self.assertEqual(plan["plan"]["selected"], ["a0", "a1", "b0", "b1", "c0", "c1"])
        self.assertEqual(plan["plan"]["diameter"], "32/729")
        after = resilient.observe(plan, {"opened": saved("opened")["input"]["opened"]})
        self.assertEqual(after["ranges"], [["728/729", "730/729"]])
        self.assertEqual(saved("screen")["status"], "excluded")

    def test_positive_screen(self):
        spec = saved("plan")["input"]
        rows = saved("planes")["probes"]
        for c in [Q(0), Q(1, 3), Q(-2)]:
            vals = {name: str(Q(r["base"]) + c * Q(r["row"][3])) for name, r in rows.items()}
            vals.update(c0="21", c1="33")
            r = amplitude.study({"measurements": spec | {"opened": vals}})
            self.assertEqual(r["status"], "pair" if c else "square")
            self.assertEqual(r["witness"]["ignored"], ["labC"])
            fit = Q(r["witness"]["FK"])
            self.assertLess(abs(fit - c), Q(1, 50))

    def test_conflict_separate_from_exclusion(self):
        spec = saved("plan")["input"]
        vals = {name: "10000" for name in spec["scans"]}
        self.assertEqual(
            amplitude.study({"measurements": spec | {"opened": vals}})["status"], "conflict"
        )
        with self.assertRaises(ValueError):
            amplitude.study({"measurements": spec})

    def test_incomplete_scan(self):
        spec = saved("plan")["input"]
        del spec["scans"]["c1"]
        with self.assertRaises(ValueError):
            resilient.study(spec)

    def test_audit(self):
        r = saved("screen")
        r["tests"][1]["nodes"][0]["fit"]["conflict"]["0"] = "2"
        with self.assertRaises(ValueError):
            amplitude.audit(r)
        r = saved("both")
        r["status"] = "pair"
        with self.assertRaises(ValueError):
            amplitude.audit(r)

    def test_workflow_resume(self):
        path = ROOT / "examples/workflow/amplitude.toml"
        partial = workflow.run(path, through="plan")
        self.assertNotIn("opened", partial["results"])
        self.assertNotIn("opened", partial["results"]["plan"]["input"])
        self.assertEqual(
            workflow.run(path, prior=partial),
            workflow.replay(ROOT / "reports/workflow/amplitude.json"),
        )

    def test_lean_roundtrip(self):
        for name in LEAN:
            self.assertEqual(
                amplitude_lean.certificate(saved(name)), (EX / (name + ".lean")).read_text()
            )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            output = Path(tmp) / "r.json"
            self.assertEqual(amplitude.main([str(EX / "gravity.toml"), "--json", str(output)]), 0)
            self.assertEqual(amplitude.main(["--audit", str(output)]), 0)
            self.assertTrue(commands.replay_one(output)["ok"])
            self.assertEqual(amplitude.replay(output), saved("gravity"))
