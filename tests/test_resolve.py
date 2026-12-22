"""Joint null tests, exact fractional projections and portfolio certificates."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch

from physics_cas import lab, repair, resolve
from physics_cas.resolve_bounds import interval
from physics_cas.resolve_models import paired, portfolios, read
from physics_cas.resolve_search import key, radius
from research.resolve_checks import PAIR, field
from research.resolve_inputs import spec


def box():
    return {
        "parameters": ["x", "y"],
        "channels": {"x": "x", "y": "y", "sum": "x+y+1", "diff": "x-y"},
        "data": [["x1", "x", [], "3", "1"], ["y1", "y", [], "4", "1"]],
        "effects": {"ratio": ["x-y", "x"]},
    }


class ResolveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.shell = resolve.study(spec("shell"))
        cls.drift = resolve.study(spec("drift"))
        cls.lunar = resolve.study(spec("lunar"))
        cls.mismatch = resolve.study(spec("mismatch"))

    def test_fractional_box_against_vertices(self):
        rng = Random(33)
        for _ in range(16):
            s = box()
            a, b, c, d, e = [rng.randint(-5, 5) for _ in range(5)]
            s["effects"]["ratio"] = [f"{a}*x+{b}*y+{c}", f"{d}*x+{e}*y+50"]
            r = resolve.audit(resolve.study(s))["effects"]["ratio"]
            values = [Q(a * x + b * y + c, d * x + e * y + 50) for x, y in product((2, 4), (3, 5))]
            self.assertEqual(r["prior"]["range"], [str(min(values)), str(max(values))])
            self.assertEqual(r["null"] is not None, min(values) <= 0 <= max(values))

    def test_discovery_without_targets(self):
        s = box()
        s["nuisance"] = ["y"]
        s["data"].append(["total", "sum", [], "8", "1"])
        s["effects"] = {}
        a = resolve.audit(resolve.study(s))["structure"]
        self.assertEqual(a["rank"], 2)
        self.assertEqual(len(a["observables"]), 1)
        (relation,) = a["identities"]
        self.assertEqual(relation["weights"], {"total": "1", "x1": "-1", "y1": "-1"})
        self.assertEqual(relation["center"], "0")
        self.assertEqual(relation["error"], "3")

    def test_joint_null_stricter_than_individual(self):
        s = box()
        s["effects"] = {"a": "x-2", "b": "y-3"}
        s["data"].append(["total", "sum", [], "8", "0"])
        s["joint"] = ["a", "b"]
        r = resolve.audit(resolve.study(s))
        self.assertTrue(all(v["null"] for v in r["effects"].values()))
        self.assertIn("conflict", r["joint"])
        s["effects"]["b"] = "y-5"
        self.assertIn("point", resolve.audit(resolve.study(s))["joint"])

    def test_conflict_in_full_model(self):
        s = box()
        s["data"].append(["twice", "x", [], "0", "1"])
        r = resolve.audit(resolve.study(s))
        self.assertIn("conflict", r["fit"])
        self.assertFalse(r["effects"])
        self.assertIn("linear_combination", resolve.certificate(r))

    def test_budgeted_selection_against_unpruned(self):
        for report, name in [(self.shell, "composition"), (self.lunar, "nonlinearity")]:
            p = read(report["input"])
            e = field(report, name)
            results = []
            for price, size, ids in portfolios(p):
                g = p.effects[name]
                domain = interval(paired(p, g, ids), g.pad(), e["null"] * 2)
                results.append((key(radius(domain)), price, size, ids))
            score, cost, _, ids = min(results)
            plan = e["design"]
            self.assertEqual(plan["cost"], cost)
            self.assertEqual(plan["selected"], [p.probes[i].name for i in ids])
            self.assertEqual(str(score[1]), plan["hidden"])
        self.assertLess(len(field(self.shell)["design"]["trials"]), 17)

    def test_sharp_null_threshold(self):
        s = box()
        s["effects"] = {"x0": "x-3"}
        s["probes"] = [["one", "x", [], "1/10", 1], ["copy", "x", [], "1/10", 1]]
        r = resolve.audit(resolve.study(s))
        d = r["effects"]["x0"]["design"]
        self.assertEqual(d["selected"], ["one"])
        self.assertEqual(d["hidden"], "1/5")
        common = d["trials"][d["index"]]["common"]["one"]
        e = field(resolve.observe(r, ["one=" + common]), "x0")
        self.assertIsNotNone(e["null"])
        self.assertEqual(radius(e["prior"]), Q(1, 5))
        e = field(resolve.observe(r, ["one=3.10001"]), "x0")
        self.assertIsNone(e["null"])

    def test_calibration_changes_design(self):
        d = field(self.drift)["design"]
        self.assertEqual(d["selected"], ["low", "wide", "calibration"])
        self.assertEqual(d["hidden"], "149/40500")
        before = resolve.observe(self.drift, PAIR)
        self.assertIsNotNone(field(before)["null"])
        self.assertEqual(field(before)["design"]["selected"], ["calibration"])
        after = resolve.audit(resolve.observe(before, ["calibration=0"]))
        self.assertIsNone(field(after)["null"])
        self.assertIn("calibration", after["structure"]["numerators"]["composition"]["weights"])
        self.assertEqual(self.drift["input"], spec("drift"))

    def test_physics_observable(self):
        r = resolve.audit(resolve.observe(self.shell, PAIR))
        self.assertIsNone(field(r)["null"])
        f = r["structure"]["numerators"]["composition"]
        self.assertEqual(f["center"], "1/125")
        self.assertEqual(f["error"], "551/648000")
        self.assertEqual(self.shell["structure"]["rank"], 2)
        self.assertEqual(r["structure"]["rank"], 4)
        self.assertEqual(len(r["structure"]["observables"]), 2)
        self.assertTrue(field(r, "reference")["null"])

    def test_composition_assumption(self):
        self.assertEqual(
            self.lunar["structure"]["observables"][0]["coefficients"], {"B": "1", "G": "-1/4"}
        )
        self.assertEqual(len(self.mismatch["structure"]["observables"]), 1)
        world = field(self.mismatch, "nonlinearity")
        self.assertIsNone(world["prior"]["range"])
        self.assertEqual(world["prior"]["ray"], ["1", "0", "0", "89/50"])
        self.assertIsNone(world["design"]["hidden"])
        s = deepcopy(self.mismatch["input"])
        s["probes"].append(["mismatch", "offset", [], "0.01", 1])
        d = field(resolve.audit(resolve.study(s)), "nonlinearity")["design"]
        self.assertIn("mismatch", d["selected"])
        self.assertIsNotNone(d["hidden"])

    def test_repair_transfer(self):
        for case in ("orbits", "broken"):
            r = repair.study(spec(case))
            with self.assertRaises(ValueError):
                repair.study(spec(case), ["u", "b"])
            s = resolve.transfer(r, ["u", "b"])
            self.assertEqual(s["effects"], {"d3_0_2_0": "-2*c0 + c2", "d2_1_0_0": "c1 - 3"})
            result = resolve.audit(resolve.study(s))
            self.assertEqual("conflict" in result["joint"], case == "broken")
            with self.assertRaises(ValueError):
                resolve.transfer(r, ["b", "u"])

    def test_malformed_inputs(self):
        for change in [
            {"channels": {"x": "x*y", "y": "y"}},
            {"channels": {"x": "x/x", "y": "y"}},
            {"nuisance": ["bad"]},
            {"anchors": ["wrong"]},
            {"joint": ["unknown"]},
            {"effects": {"f": ["x", "x-2"]}},
            {"effects": {"f": ["x", "x-4"]}},
            {"budget": True},
            {"probes": [["x1", "sum", [], "0", 1]]},
            {"probes": [["probe", "sum", [], "-1", 1]]},
            {"probes": [["probe", "sum", [], "1", 0]]},
        ]:
            with self.assertRaises(ValueError):
                resolve.study(box() | change)
        s = box()
        s["data"] = s["data"][:1]
        s["effects"] = {"f": ["x", "y"]}
        with self.assertRaises(ValueError):
            resolve.study(s)
        r = spec("shell")
        r["probes"][0][2][1] = "1"
        with self.assertRaises(ValueError):
            read(r)

    def test_certificate_order_after_json_roundtrip(self):
        # JSON canonicalizes dictionary keys. The serialized proof must not
        # depend on the declaration order of the effects or their numerators.
        for r in (self.shell, self.lunar, self.mismatch):
            stored = json.loads(lab.encode(r))
            self.assertEqual(resolve.certificate(r), resolve.certificate(stored))
            self.assertEqual(
                resolve.certificate(r), resolve.certificate(resolve.study(stored["input"]))
            )

    def test_audit_without_solver(self):
        with (
            patch("physics_cas.repair_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.repair_fit.eliminate", side_effect=AssertionError),
            patch("physics_cas.resolve_bounds.invisible", side_effect=AssertionError),
        ):
            for r in (self.shell, self.lunar, self.drift, self.mismatch):
                self.assertEqual(resolve.audit(json.loads(lab.encode(r))), r)

    def test_tampering(self):
        for path, value in [
            (("prior", "edges", 0, "value"), "0"),
            (("denominator", "proof", 0, "dual"), {}),
            (("design", "selected"), []),
            (("design", "trials", 0, "breakers"), []),
            (("design", "trials", 0, "domain", "edges", 0, "dual"), {}),
            (("design", "trials", 0, "domain", "edges", 1, "point", 0), "700"),
            (("design", "structure", "numerators", "composition", "bias"), "1"),
        ]:
            r = deepcopy(self.shell)
            t = field(r)
            for k in path[:-1]:
                t = t[k]
            self.assertNotEqual(t[path[-1]], value)
            t[path[-1]] = value
            with self.assertRaises(ValueError):
                resolve.audit(r)
        r = deepcopy(self.mismatch)
        field(r, "nonlinearity")["prior"]["ray"][-1] = "0"
        with self.assertRaises(ValueError):
            resolve.audit(r)

    def test_cli_and_replay(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            p = str(Path(d) / "before.json")
            out = str(Path(d) / "after.json")
            self.assertEqual(resolve.main(["examples/resolve/lunar.toml", "--json", p]), 0)
            self.assertEqual(resolve.main(["--resume", p, "--read", "balance=0", "--json", out]), 0)
            self.assertEqual(resolve.main(["--audit", out]), 0)
            self.assertEqual(resolve.main(["--replay", out]), 0)
            self.assertEqual(
                resolve.main(["--resume", p, "--read", "balance=1", "--read", "balance=3"]), 1
            )
            self.assertEqual(
                resolve.main(["--resume", p, "--read", "long=3", "--read", "balance=1"]), 1
            )
            with self.assertRaises(SystemExit):
                resolve.main(["--resume", p, "--read", "balance=1", "--json", p])
            with self.assertRaises(SystemExit):
                resolve.main(["--from-repair", p])
