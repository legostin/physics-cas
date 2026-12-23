"""Inverse spectral ambiguity, subspace obstructions and phase-free transfer."""

import copy
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import channels, channels_lean, commands, workflow
from physics_cas.channels_inverse import solve
from physics_cas.channels_power import canonical, eliminate
from physics_cas.duality_maps import poly, x
from research.channels_checks import LEAN, ROOT, bridge, local, read, verify_ladder


def model(gap, anchor="0", **kwargs):
    return {
        "variables": ["x"],
        "trace": "0",
        "determinant": "-(" + gap + ")",
        "anchor": [anchor],
        **kwargs,
    }


def parent(key):
    return {"parent": {"duality": {"pairs": [[2, 3]]}, **read(key)}}


class SpectrumTests(unittest.TestCase):
    def test_axial(self):
        spec = read("axial")["spectrum"]
        inv, (m,), coords = solve(spec)
        self.assertEqual((inv["count"], inv["scope"], inv["status"]), (1, "real", "unique"))
        self.assertTrue(inv["models"][0]["fixed_basis"])
        x, e, w, k = coords
        p = x**2 - 2 * x**3 + e**2 * x**4 - k
        self.assertEqual(sp.expand(m.coupling - 2 * x * e * w * p), 0)
        self.assertEqual(sp.expand(m.diagonal - 3 * p * x), 0)
        self.assertEqual(local(spec), [["225/16", "9/4"], ["9/4", "129/16"]])

    def test_distinguish(self):
        raw = channels.study(read("ambiguous"))
        r = raw["inverse"]
        self.assertEqual(r["count"], 2)
        self.assertEqual(r["distinguish"], {"point": ["1"], "first": ["11", "13"]})
        for first in r["distinguish"]["first"]:
            data = {"calibration": [{"point": ["1"], "first": first}]}
            actual = channels.observe(raw, data)["inverse"]
            self.assertEqual(actual["status"], "unique")
            self.assertFalse(actual["models"][0]["fixed_basis"])
        self.assertNotIn("calibration", raw["input"]["spectrum"])

    def test_impossible_calibration(self):
        raw = channels.study(read("ambiguous"))
        result = channels.observe(raw, {"calibration": [{"point": ["1"], "first": "12"}]})
        self.assertEqual(result["inverse"]["status"], "excluded")

    def test_global_choice_of_point(self):
        spec = model("(1+x^2)*(1+4*y^2)*(1+9*z^2)")
        spec.update(variables=["x", "y", "z"], anchor=["0"] * 3)
        r = solve(spec)[0]
        self.assertEqual(r["count"], 4)
        choices = r["distinguish"]
        self.assertEqual(len(set(choices["first"])), 4)
        for v in choices["first"]:
            data = spec | {"calibration": [{"point": choices["point"], "first": v}]}
            self.assertEqual(solve(data)[0]["status"], "unique")

    def test_repeated_factors(self):
        for n in range(1, 8):
            inv = solve(model(f"(x^2+1)^{n}"))[0]
            self.assertEqual(inv["count"], n // 2 + 1)
            self.assertEqual(inv["scope"], "real")

    def test_nonzero_anchor(self):
        inv, (m,), (u,) = solve(model("x^2+9", "4"))
        self.assertEqual(inv["status"], "unique")
        self.assertEqual(m.diagonal.subs(u, 4), 5)
        self.assertEqual(m.coupling.subs(u, 4), 0)

    def test_rank_three(self):
        report = channels.study(read("excluded"))
        self.assertEqual(report["inverse"]["status"], "excluded")
        self.assertEqual(report["inverse"]["factors"][0]["absolute"], "quadric")
        with self.assertRaises(ValueError):
            channels_lean.certificate(report)

    def test_unknown_is_not_negative(self):
        # sqrt(2) gives a real coupling beyond the rational enumeration.
        r = solve(model("x^2+2", "1/2"))[0]
        self.assertEqual((r["scope"], r["status"]), ("rational", "unresolved"))
        partial = solve(model("(x^2+2)^2"))[0]
        self.assertEqual((partial["status"], partial["count"]), ("partial", 1))

    def test_separable(self):
        data = read("polynomial")
        model = data["spectrum"]
        unfixed = solve(model | {"separable": False})[0]
        chosen = solve(model)[0]
        self.assertGreater(unfixed["count"], 1)
        self.assertEqual(chosen["count"], 1)
        self.assertEqual(chosen["before"], unfixed["count"])

    def test_no_fixed_basis(self):
        spec = read("ambiguous")["spectrum"] | {"separable": True}
        self.assertEqual(solve(spec)[0]["status"], "excluded")

    def test_linear_and_constant_gap(self):
        self.assertEqual(solve(model("1+x"))[0]["status"], "excluded")
        self.assertEqual(solve(model("9"))[0]["models"][0]["coupling"], "0")

    def test_invalid(self):
        for v in ("0", "2", "x^2", "1/x", "x/x", "2.0", "__import__('os')"):
            with self.subTest(v=v), self.assertRaises(ValueError):
                solve(model(v))
        for change in (
            {"variables": ["x", "x"]},
            {"axis": "y"},
            {"separable": 1},
            {"anchor": [0]},
            {"anchor": []},
            {"calibration": True},
            {"extra": 1},
        ):
            with self.assertRaises(ValueError):
                solve(model("1+x^2") | change)

    def test_tamper_report(self):
        r = channels.study(read("ambiguous"))
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "run.json"
            file.write_text(json.dumps(r))
            self.assertTrue(commands.replay_one(file)["ok"])
            r["inverse"]["models"][0]["coupling"] = "0"
            file.write_text(json.dumps(r))
            self.assertFalse(commands.replay_one(file)["ok"])


class TransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pair = channels.study(parent("cross"))
        cls.chain = channels.study(parent("ladder"))

    def test_raw_two_fields(self):
        data = read("polynomial")
        result = channels.study(data)["power"]
        self.assertEqual(result["targets"]["two.b"]["coefficients"], {"one.b": "1"})
        data["transport"]["patches"][1]["rate"] = "2"
        self.assertEqual(
            channels.study(data)["power"]["targets"]["two.b"]["status"], "underdetermined"
        )

    def test_nullspace(self):
        rows = {
            "a": sp.Matrix([[1, 2, 0]]),
            "b": sp.Matrix([[0, 2, 1]]),
            "c": sp.Matrix([[1, 4, 1]]),
        }
        target = eliminate(rows, ["a"])["b"]
        v = sp.Matrix(list(map(sp.Rational, target["perturbation"])))
        self.assertEqual((rows["a"] * v)[0], 0)
        self.assertTrue(max(map(abs, v)) <= sp.S.Half)
        self.assertNotEqual((rows["b"] * v)[0], 0)
        self.assertEqual(eliminate(rows, ["a", "b"])["c"]["coefficients"], {"a": "1", "b": "1"})

    def test_reversal(self):
        key, rev = canonical(poly(x + x**2), poly(x**3 + 1))
        other, opposite = canonical(poly(1 - x + (1 - x) ** 2), poly((1 - x) ** 3 + 1))
        self.assertEqual(key, other)
        self.assertNotEqual(rev, opposite)

    def test_variable_directions_rejected(self):
        data = channels.observe(channels.study(read("ambiguous")), read("calibrate"))["input"]
        with self.assertRaisesRegex(ValueError, "зависят"):
            channels.study(
                data
                | {
                    "transport": {
                        "speed": "1",
                        "patches": [{"point": {}, "name": "x", "span": "2"}],
                        "known": ["x.a"],
                    }
                }
            )

    def test_cross_law(self):
        self.assertEqual(self.pair["inverse"], channels.study(read("axial"))["inverse"])
        power = self.pair["power"]
        z = power["targets"]["right.b"]
        self.assertEqual(
            z["coefficients"], {"left.a": "28/33", "left.b": "-35/11", "right.a": "10/3"}
        )
        self.assertEqual(z["gain"], "81/11")
        left, right = power["patches"].values()
        self.assertEqual(left["minus"]["id"], right["plus"]["id"])
        self.assertNotEqual(left["minus"]["flip"], right["plus"]["flip"])
        self.assertNotEqual(left["plus"]["id"], right["minus"]["id"])

    def test_cut_dipole(self):
        data = {
            "spectrum": self.chain["spectrum"],
            "transport": copy.deepcopy(self.chain["transport"]),
        }
        data["transport"]["known"].remove("l1.a")
        targets = channels.study(data)["power"]["targets"]
        self.assertTrue(all(v["status"] == "underdetermined" for v in targets.values()))

    def test_rules(self):
        power = self.chain["power"]
        z = power["targets"]["l4.b"]
        self.assertEqual(
            z["coefficients"], {"l1.a": "1/20", "l2.a": "-1/4", "l3.a": "7/10", "l4.a": "1/2"}
        )
        self.assertEqual(power["balance"]["factor"], "3")
        for k in range(2, 9):
            target = power["targets"][f"l{k}.b"]
            self.assertEqual(Q(target["gain"]), Q(5 * k - 2, 2 * k + 4))
            self.assertEqual(sum(map(Q, target["coefficients"].values())), 1)
            self.assertEqual(power["balance"]["multiplicities"][f"l{k}"], 2 * k + 1)

    def test_bad_parent_and_samples(self):
        for change in ({"length": 1}, {"length": 25}, {"pair": [3, 2]}, {"branch": "missing"}):
            data = parent("ladder")
            data["parent"].update(change)
            with self.assertRaises(ValueError):
                channels.study(data)
        for change in (
            {"rate": "0"},
            {"span": "1/0"},
            {"point": {"u": "sqrt(-1)"}},
            {"single": True},
        ):
            data = read("polynomial")
            data["transport"]["patches"][0].update(change)
            with self.assertRaises(ValueError):
                channels.study(data)

    def test_workflow(self):
        flow = workflow.run(ROOT / "examples/workflow/channels.toml", through="ladder")
        self.assertEqual(flow["results"]["ladder"]["power"], self.chain["power"])
        self.assertEqual(flow["results"]["cross"]["power"], self.pair["power"])

    def test_two_separate_solvers(self):
        r = channels.observe(self.pair, read("cross_probe"))
        self.assertEqual(bridge(r)["prior"], "0.5706053824640147")
        self.assertNotIn("observation", self.pair)
        with self.assertRaises(ValueError):
            channels.observe(r, read("cross_probe"))

    def test_tower(self):
        r = channels.observe(self.chain, read("ladder_probe"))
        totals = verify_ladder(r)
        self.assertLess(Q(totals["tip"]), Q(1, 10**17))
        self.assertGreater(Q(totals["weighted_a"]), Q(totals["weighted_b"]))
        self.assertAlmostEqual(
            float(r["observation"][0]["test"]["l4.b"]), 0.6767864881855, places=12
        )

    def test_emitted(self):
        for k in LEAN:
            report = json.loads((ROOT / f"reports/channels/{k}.json").read_text())
            self.assertEqual(
                channels_lean.certificate(report),
                (ROOT / f"examples/channels/{k}.lean").read_text(),
            )
