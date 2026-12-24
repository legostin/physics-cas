"""Robust identification, adversarial group failures, shape bounds and replay."""

import contextlib
import io
import json
import tempfile
import tomllib
import unittest
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random
from unittest.mock import patch

from physics_cas import commands, resilient, resilient_lean, workflow
from physics_cas.resilient_models import read
from research.resilient_checks import LEAN, cheaper, pulses, vertices
from research.resilient_inputs import EXAMPLES, ROOT, curve

REPORTS = ROOT / "reports/resilient"


def saved(k):
    return json.loads((REPORTS / (k + ".json")).read_text())


def scalar():
    return {
        "names": ["x"],
        "terms": 1,
        "faults": 1,
        "target": ["1"],
        "tolerance": "1",
        "options": {f"m{i}": [f"g{i}", ["1"], "1/2", i + 1] for i in range(4)},
    }


def structural():
    return {
        "names": ["x", "y"],
        "terms": 1,
        "faults": 0,
        "target": ["1", "0"],
        "precision": True,
        "rows": {"base": ["-", ["1", "1"], "1", "0"]},
        "options": {"q": ["-", ["1", "-1"], "1", 1]},
    }


class Survey(unittest.TestCase):
    def test_disjoint_predictions(self):
        spec = scalar() | {
            "options": {},
            "rows": {"a": ["a", ["1"], "1", "1"], "b": ["b", ["1"], "5", "1"]},
        }
        r = resilient.study(spec)
        self.assertEqual(r["ranges"], [["0", "2"], ["4", "6"]])
        self.assertFalse(r["all_active"])
        self.assertEqual(r["status"], "ambiguous")

    def test_shared_fault(self):
        rows = {
            "a": ["same", ["1"], "2", "0"],
            "b": ["same", ["1"], "9", "0"],
            "c": ["-", ["1"], "1", "0"],
        }
        r = resilient.study(scalar() | {"rows": rows})
        self.assertEqual(r["ranges"], [["1", "1"]])
        self.assertEqual(r["trials"][1]["min_faults"], 1)
        self.assertEqual(
            resilient.study(scalar() | {"rows": rows, "groups": {"b": "other"}})["status"],
            "conflict",
        )

    def test_nuisance(self):
        s = {
            "names": ["g", "offset"],
            "terms": 1,
            "always": ["offset"],
            "faults": 0,
            "target": ["1", "0"],
            "tolerance": "1/5",
            "rows": {"a": ["-", ["1", "1"], "3", "1/10"], "b": ["-", ["-1", "1"], "1", "1/10"]},
        }
        self.assertEqual(resilient.study(s)["ranges"], [["9/10", "11/10"]])

    def test_zero_support(self):
        r = resilient.study(scalar() | {"terms": 0})
        self.assertEqual(r["ranges"], [["0", "0"]])
        self.assertEqual(r["plan"]["diameter"], "0")

    def test_unbounded(self):
        r = resilient.study(scalar())
        self.assertIsNone(r["ranges"])
        self.assertIn("ray", r["trials"][1]["nodes"][0])
        self.assertEqual(r["plan"]["diameter"], "1")

    def test_necessary_sparsity(self):
        r = resilient.study(structural() | {"rows": {}})
        self.assertFalse(r["all_active"])
        self.assertEqual(r["precision"]["scale"], "0")
        self.assertEqual(r["status"], "ambiguous")

    def test_existing_fault_consumes_budget(self):
        rows = {"anchor": ["-", ["1"], "2", "1"], "bad": ["g1", ["1"], "6", "0"]}
        r = resilient.study(scalar() | {"rows": rows})
        self.assertEqual(r["plan"]["selected"], ["m0"])
        self.assertEqual(
            resilient.study(scalar() | {"rows": rows, "groups": {"m0": "g1"}})["plan"]["selected"],
            ["m2"],
        )


class Plans(unittest.TestCase):
    def test_costs(self):
        r = resilient.study(scalar())
        self.assertEqual(r["plan"]["cost"], 6)
        self.assertEqual(r["plan"]["selected"], ["m0", "m1", "m2"])
        self.assertEqual(r["plan"]["cuts"][0]["need"], 3)

    def test_repeated_device(self):
        r = resilient.study(scalar() | {"groups": {"m0": "g1", "m2": "g3"}})
        self.assertEqual(r["status"], "ambiguous")
        certified = resilient.study(scalar() | {"groups": {"m3": "-"}})
        self.assertEqual(certified["plan"]["selected"], ["m3"])

    def test_boundary(self):
        r = resilient.study(structural())
        self.assertEqual(r["precision"]["scale"], "1")
        self.assertEqual(r["status"], "ambiguous")
        s = structural()
        s["options"]["q"][2] = "1/2"
        r = resilient.study(s)
        self.assertEqual(r["precision"]["scale"], "2")
        self.assertEqual(r["status"], "open")

    def test_immutable(self):
        s = structural()
        s["options"]["q"][2] = "0"
        self.assertNotIn("scale", resilient.study(s)["precision"])

    def test_one_time_opening(self):
        r = resilient.study(scalar())
        got = resilient.observe(r, {"opened": {"m1": "4"}})
        self.assertNotIn("m1", got["menu"])
        with self.assertRaises(ValueError):
            resilient.observe(got, {"opened": {"m1": "1"}})

    def test_exhaustive_independent(self):
        # A scalar model reduces to interval intersections. Enumerate both masks
        # and every subset without using the production LP or cutting planes.
        rng = Random(57)
        g = ["a", "b", "c", "d", "-"]
        for _ in range(15):
            s = scalar()
            s["rows"] = {
                f"q{i}": [rng.choice(g), ["1"], str(rng.randrange(-2, 3)), str(rng.randrange(3))]
                for i in range(3)
            }
            s["options"] = {
                f"f{i}": [rng.choice(g), ["1"], str(Q(rng.randrange(3), 2)), rng.randrange(1, 6)]
                for i in range(6)
            }
            model = resilient.study(s)
            choices = []
            for mask in [None, *g[:-1]]:
                rows = [(int(v), int(w)) for group, _, v, w in s["rows"].values() if group != mask]
                a = max((v - w for v, w in rows), default=-100)
                b = min((v + w for v, w in rows), default=100)
                if a <= b:
                    choices.append((mask, a, b))
            if not choices:
                self.assertEqual(model["status"], "conflict")
                continue
            possible = []
            for n in range(7):
                for ids in combinations(s["options"], n):
                    widths = []
                    for (a, l, u), (b, r, v) in product(choices, repeat=2):
                        gap = min(
                            [Q(500)]
                            + [
                                2 * Q(s["options"][i][2])
                                for i in ids
                                if s["options"][i][0] not in (a, b)
                            ]
                        )
                        if max(l - v, -gap) <= min(u - r, gap):
                            widths.append(min(u - r, gap))
                    if max(widths) <= 1:
                        possible.append((sum(s["options"][i][3] for i in ids), ids, max(widths)))
            if not possible:
                self.assertEqual(model["status"], "ambiguous")
                continue
            cost, ids, width = min(possible)
            plan = model["plan"]
            self.assertEqual(
                (plan["cost"], tuple(plan["selected"]), Q(plan["diameter"])), (cost, ids, width)
            )

    def test_full_pulse_scan(self):
        report = pulses({"pulses": saved("pulses"), "robust": saved("robust")})
        self.assertEqual(report["plans"], 256)
        self.assertGreater(Q(report["margin"]), 0)

    def test_desi(self):
        r = saved("desi")
        self.assertEqual(cheaper(r), 176)
        self.assertEqual(len(vertices(r)), 4)
        self.assertEqual(r["plan"]["cost"], 4)
        self.assertTrue(Q("1.200733") < Q(r["precision"]["scale"]) < Q("1.200734"))


class Shape(unittest.TestCase):
    def test_threshold(self):
        r = resilient.audit(saved("shape"))
        self.assertEqual(r["status"], "negative")
        self.assertLess(Q(r["relative"]) / 2, Q("-0.06168"))
        self.assertEqual(Q(r["boundary"]["lower"]["growth"]), Q("3.2531093389"))
        self.assertEqual(Q(r["boundary"]["upper"]["growth"]), Q("3.2531093390"))

    def test_control(self):
        self.assertEqual(resilient.study(curve(Q(5, 4))), saved("wide"))
        self.assertEqual(saved("wide")["status"], "witness")

    def test_zero_growth(self):
        r = resilient.study(curve() | {"growth": "0"})
        self.assertEqual(r["status"], "negative")

    def test_insufficient(self):
        s = {
            "curve": [["a", "-", "1", "2", "2"], ["b", "-", "2", "1", "1"]],
            "faults": 1,
            "growth": "1",
        }
        r = resilient.study(s)
        self.assertEqual(r["status"], "unresolved")
        r = resilient.observe(r, {"curve": [["c", "-", "3", "1", "1"]]})
        self.assertEqual(r["status"], "negative")

    def test_unbracketed(self):
        r = resilient.study(curve() | {"bracket": ["1", "2"]})
        self.assertEqual(r["boundary"]["status"], "unresolved")


class Lifecycle(unittest.TestCase):
    def test_invalid(self):
        for bad in (
            {"terms": True},
            {"faults": -1},
            {"target": ["0"]},
            {"precision": True},
            {"options": {"x": ["bad key", ["1"], "1", 1]}},
            {"opened": {"new": "1"}},
            {"costs": {"m0": 0}},
            {"groups": {"whatever": "x"}},
            {"names": ["x", "x"]},
            {"scans": {}},
        ):
            with self.subTest(example=bad), self.assertRaises(ValueError):
                read(scalar() | bad)

    def test_coupled_noise(self):
        src = {
            "unknowns": ["a"],
            "equations": ["a-x", "a-x"],
            "readings": {"x": ["0", "1"], "y": ["1", "3"]},
        }
        with self.assertRaises(ValueError):
            read({"enclose": src, "terms": 1, "faults": 1, "target": ["1"]})

    def test_plan_audit_without_lp(self):
        with (
            patch("physics_cas.repair_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.resilient_precision.maximize", side_effect=AssertionError),
        ):
            for k in ("desi", "protected", "opened", "pulses", "robust"):
                resilient.audit(saved(k))

    def test_tamper(self):
        for key in ("target", "mask", "point", "cost", "scale"):
            r = saved("desi")
            if key == "target":
                r["plan"]["cuts"][0]["targets"][0] = "1000"
            elif key == "mask":
                r["plan"]["proof"][0]["nodes"].pop()
            elif key == "point":
                r["plan"]["cuts"][0]["pair"]["points"][0][0] = "999"
            elif key == "cost":
                r["plan"]["cost"] = 3
            else:
                r["precision"]["scale"] = "100"
            with self.assertRaises((ValueError, IndexError)):
                resilient.audit(r)

    def test_replay_workflow(self):
        report = workflow.replay(ROOT / "reports/workflow/resilient.json")
        self.assertEqual(report["results"]["opened"]["supports"], [["t2"]])
        self.assertEqual(report["results"]["robust"], saved("robust"))

    def test_lean_text(self):
        for name in LEAN:
            self.assertEqual(
                resilient_lean.certificate(saved(name)), (EXAMPLES / (name + ".lean")).read_text()
            )

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            src = EXAMPLES / "shape.toml"
            path = Path(tmp) / "result.json"
            self.assertEqual(resilient.main([str(src), "--json", str(path)]), 0)
            self.assertEqual(resilient.main(["--audit", str(path)]), 0)
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(resilient.replay(path)["input"], tomllib.loads(src.read_text()))
