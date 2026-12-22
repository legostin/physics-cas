"""Response surfaces, hidden states, joint designs and cutoff-free certificates."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from physics_cas import commands, lab, response, workflow
from physics_cas.response_extend import extension
from physics_cas.response_fit import Region, Signal
from physics_cas.response_lean import certificate
from physics_cas.response_models import constant, interval_det, model
from research.response_inputs import (
    ROOT,
    cases,
    channel,
    lagrangian,
    oscillator,
    simulate,
)


def spring(a="1", b="2"):
    return channel(
        "1", "1", engine="lab", model=lagrangian("x", "m", "(vx^2-m*x^2)/2"), bounds={"m": [a, b]}
    )


def fixed(value=3):
    return channel("1", "1", engine="lab", model=lagrangian("x", "", f"(vx^2-{value}*x^2)/2"))


def simple(second=None):
    return {
        "models": {"a": spring(), "b": second or fixed()},
        "points": {"t": ["1", "0", "0", 1]},
        "budget": 1,
    }


class Responses(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases, cls.parts = cases()
        cls.plan = response.study(cls.cases["plan"])

    def test_spectral_identity_and_hidden_pole(self):
        r = self.plan
        self.assertEqual(r["structure"]["gravity|hidden"]["global"]["status"], "identity")
        self.assertEqual(r["models"]["hidden"]["cancelled"], "z - 7")
        self.assertEqual(r["models"]["hidden"]["order"], 2)
        self.assertEqual(r["poles"], {"dark": ["hidden"], "near": ["axion"]})
        self.assertNotIn("dark", r["forecasts"]["hidden"])
        self.assertIn("dark", r["forecasts"]["gravity"])

    def test_oscillator_unit_conversion(self):
        r = response.study(oscillator(False))
        self.assertEqual(r["models"]["feedback"]["order"], 1)
        self.assertEqual(r["structure"]["feedback|simple"]["cross"], "0")
        altered = oscillator(False)
        altered["models"]["simple"].pop("scales")
        self.assertEqual(
            response.study(altered)["structure"]["feedback|simple"]["global"]["status"],
            "impossible",
        )
        self.assertEqual(response.study(oscillator(True))["plan"]["selected"], ["low"])

    def test_agree_on_shell_but_not_to_first_order(self):
        item = self.plan["structure"]["axion|gravity"]
        self.assertEqual(item["global"]["status"], "impossible")
        self.assertEqual(item["lines"]["cone"]["0"]["equations"], ["(a0 - 2*a1)/32"])
        self.assertEqual(item["lines"]["cone"]["1"]["status"], "impossible")
        self.assertEqual(
            self.plan["training"]["axion"]["ranges"]["m"], ["4999/320000", "15003/320000"]
        )

    def test_automatic_loci_and_forcing(self):
        r = response.study(self.cases["fixed"])
        self.assertEqual(
            [v["z"] for v in r["structure"]["axion|gravity"]["discovered"]], ["q", "q + 1/32"]
        )
        for kind in ("gravity", "axion"):
            for key, v in r["models"][kind]["signals"].items():
                self.assertEqual(simulate(key, kind), Q(v["top"]) / Q(v["bottom"]))

    def test_all_singles_overlap(self):
        p = self.plan["plan"]
        self.assertEqual(p["selected"], ["blue", "red"])
        self.assertEqual(len(p["trials"]), 9)
        for i, t in enumerate(p["trials"]):
            if i != p["choice"]:
                self.assertTrue(all(v["status"] == "overlap" for v in t["pairs"].values()))
        self.assertEqual(p["separated"], ["axion|gravity", "axion|hidden"])

    def test_extension_across_poles(self):
        for record in self.plan["extension"].values():
            self.assertEqual(record["nonnegative"], ["m"])
            self.assertEqual([len(t["branches"]) for t in record["trials"]], [4, 4, 4])
            self.assertTrue(all("dual" in b for b in record["trials"][-1]["branches"]))
        self.assertIn("rcases Response.window", certificate(self.plan))

    def test_zero_denominator_branch_is_not_a_witness(self):
        m = model("a", spring())
        x = m.params[0]
        samples = {"t": Signal(x, x, Q(0), Q(0))}
        r = extension(m, samples, {"t": (Q(2), Q(2))}, None)
        self.assertEqual(r["status"], "unresolved")
        self.assertEqual(extension(m, samples, {}, None)["status"], "skipped")

    def test_envelope_controls(self):
        point = deepcopy(self.cases["plan"])
        point["models"]["gravity"]["envelope"] = False
        nominal = response.study(point)
        self.assertEqual(nominal["models"]["gravity"]["scope"], "representative")
        self.assertEqual(nominal["models"]["gravity"]["signals"]["red"]["envelope"], "0")
        self.assertGreater(Q(self.plan["models"]["gravity"]["signals"]["red"]["envelope"]), 0)
        self.assertEqual(response.study(self.cases["wide"])["plan"]["selected"], [])

    def test_unobserved_drift_is_inconclusive(self):
        s = oscillator(False)
        altered = s["models"]["feedback"]["model"]
        for row in altered["data"]:
            row[-1] = "1/10"
        s["data"] = {"zero": "68/1000"}
        s["points"]["zero"][2] = "0"
        r = response.study(s)
        self.assertEqual(r["training"]["feedback"]["status"], "outer")
        self.assertEqual(r["training"]["simple"]["status"], "excluded")

    def test_bilinear_lift(self):
        p = simple(spring("2", "3"))
        r = response.study(p)
        self.assertEqual(r["structure"]["a|b"]["global"]["status"], "witness")
        self.assertEqual(r["plan"]["trials"][1]["pairs"]["a|b"]["common"], {"t": "1/2"})
        r = response.study(simple(spring("3", "4")))
        self.assertEqual(r["plan"]["selected"], ["t"])
        self.assertEqual(r["extension"], {})
        self.assertEqual(response.audit(r), r)

    def test_product_relaxation_contains_true_pairs(self):
        a, b = model("a", spring("-3", "5")), model("b", spring("-2", "4"))
        region = Region(a, b)
        for x in range(-3, 6):
            for y in range(-2, 5):
                for row in region.rows:
                    self.assertLessEqual(
                        abs(
                            sum(u * v for u, v in zip(row.row, (x, y, x * y), strict=True))
                            - row.residual
                        ),
                        row.width,
                    )

    def test_conditional_bounds(self):
        s = simple()
        s["points"]["x"] = ["2", "0", "1/20", 1]
        s["data"] = {"x": "3/4"}
        r = response.study(s)
        self.assertEqual(r["training"]["a"]["ranges"]["m"], ["5/4", "10/7"])
        self.assertEqual(r["forecasts"]["a"]["t"]["readings"], ["7/10", "4/5"])
        self.assertEqual(r["plan"]["active"], ["a"])

    def test_intervals_touch(self):
        s = simple(fixed(4))
        s["points"]["t"][2] = "1/8"
        r = response.study(s)
        self.assertEqual(r["plan"]["selected"], [])
        self.assertEqual(r["plan"]["trials"][1]["pairs"]["a|b"]["common"], {"t": "3/8"})

    def test_empty_and_nonminimal(self):
        s = simple()
        s["models"]["a"] = channel(
            "1 0", "0 1", engine="lab", model=lagrangian("x y", "", "(vx^2+vy^2-x^2-2*y^2)/2")
        )
        r = response.study(s)
        self.assertEqual(r["models"]["a"]["order"], 0)
        self.assertEqual(r["models"]["a"]["response"], "0")
        self.assertEqual(interval_det([]), constant(1))

    def test_pole_guard(self):
        s = simple()
        s["points"]["t"][1] = "3/2"
        self.assertEqual(response.study(s)["poles"], {"t": ["a"]})
        with self.assertRaises(ValueError):
            response.study(s | {"data": {"t": "0"}})

    def test_domain_of_scaled_action(self):
        s = simple()
        s["models"]["a"] = channel(
            "1",
            "1",
            engine="lab",
            model=lagrangian("x", "q", "(q-4)*(vx^2-x^2)/2"),
            scales=["2", "1", "1", "1"],
        )
        self.assertEqual(response.study(s)["poles"], {"t": ["a"]})

    def test_disallow_nonlinear_and_odd(self):
        for L in ("(vx^2-x^4)/2", "(vx^2-m*m*x^2)/2", "(vx^2-x^2)/2+x"):
            with self.assertRaises(ValueError):
                model("a", spring() | {"model": lagrangian("x", "m", L)})
        with self.assertRaises(ValueError):
            model("a", spring() | {"squared": ["m"]})
        with self.assertRaises(ValueError):
            model(
                "a",
                channel(
                    "1 0",
                    "0 1",
                    engine="lab",
                    model=lagrangian("x y", "", "(vx^2+vy^2-x^2-y^2)/2+vx*y"),
                ),
            )

    def test_dimension_and_scale_mismatch(self):
        for change in (
            {"units": [[1, 0, 0, 0], [0, 0, 0, 0]]},
            {"scales": ["0"] * 4},
            {"source": ["0"]},
            {"slack": "-1"},
            {"squared": ["r"]},
            {"bounds": {"k": ["1", "2"]}},
        ):
            with self.assertRaises(ValueError):
                response.study(simple(fixed() | change))

    def test_phase_protocol(self):
        for label, expected in (("read", "excluded"), ("other", "witness")):
            r = response.observe(self.plan, self.parts[label])
            self.assertEqual(r["plan"], self.plan["plan"])
            self.assertEqual(r["forecasts"], self.plan["forecasts"])
            self.assertEqual(r["validation"]["axion"]["status"], expected)
            with self.assertRaises(ValueError):
                response.observe(r, self.parts[label])
        for bad in ({}, {"opened": {"red": "3"}}, {"opened": {"red": "0", "cold": "1"}}):
            with self.assertRaises(ValueError):
                response.observe(self.plan, bad)

    def test_recheck_without_response_optimization(self):
        r = response.study(simple(spring("3", "4")))
        with (
            patch("physics_cas.repair_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.response_extend.maximize", side_effect=AssertionError),
        ):
            response.audit(r)
        for path in (
            ("structure", "axion|gravity", "cross"),
            ("plan", "choice"),
            ("extension", "axion|gravity", "trials", 2, "branches", 0, "dual"),
            ("forecasts", "axion", "red", "readings"),
            ("training", "axion", "ranges", "m"),
        ):
            change = deepcopy(self.plan)
            dst = change
            for key in path[:-1]:
                dst = dst[key]
            dst[path[-1]] = {} if path[-1] == "dual" else "forged"
            with self.assertRaises(ValueError):
                response.audit(change)

    def test_workflow_join(self):
        r = workflow.run(ROOT / "workflow/response.toml", "plan")
        self.assertEqual(r["results"]["plan"], self.plan)
        self.assertNotIn("opened", r["results"])
        for bad in ({"engine": "feedback"}, {"model": {}}):
            steps = deepcopy(r["steps"])
            steps[-1]["data"]["models"]["axion"].update(bad)
            with self.assertRaises(ValueError):
                workflow.study(steps)

    def test_command_and_nested_replay(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            path = Path(tmp) / "plan.json"
            out = Path(tmp) / "after.json"
            src = ROOT / "response"
            self.assertEqual(response.main([str(src / "plan.toml"), "--json", str(path)]), 0)
            self.assertEqual(
                response.main(
                    ["--resume", str(path), "--read", str(src / "read.toml"), "--json", str(out)]
                ),
                0,
            )
            self.assertEqual(response.main(["--audit", str(out)]), 0)
            self.assertTrue(commands.replay_one(out)["ok"])
            change = json.loads(out.read_text())
            change["plan"]["choice"] = 0
            out.write_text(lab.encode(change))
            self.assertEqual(response.main(["--audit", str(out)]), 1)
            self.assertFalse(commands.replay_one(out)["ok"])
