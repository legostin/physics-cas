"""Independent pair checks, shared gains, strict contacts and out-of-sample transfer."""

import copy
import json
import tempfile
import unittest
from itertools import product
from pathlib import Path
from random import Random

from physics_cas import commands, index, index_lean, lab, workflow
from physics_cas.index_audit import check_report
from physics_cas.index_fit import solve
from physics_cas.index_models import SHAPES, read
from research.index_inputs import ROOT, examples


def fixed(rows, **kw):
    return {
        "features": ["x"],
        "train": [[f"r{i}", "g", x, y] for i, (x, y) in enumerate(rows)],
        **kw,
    }


class IndexTests(unittest.TestCase):
    def test_shapes(self):
        result = index.study(fixed([("1", "1"), ("4", "2")]))
        self.assertEqual(
            result["training"], ["monotone.x", "sublinear.x", "transition.x", "root.x"]
        )
        check_report(result)
        self.assertIn("IndexLaw.bend", index_lean.certificate(result))

    def test_contact_and_exact_threshold(self):
        spec = fixed([("1", "3"), ("1", "2")], shapes=["monotone"])
        row = index.study(spec)["models"]["monotone.x"]
        self.assertEqual(row["training_threshold"]["factor_squared"], "3/2")
        self.assertEqual(row["training"]["status"], "excluded")
        spec["train"][1][-1] = ["2", "3"]
        self.assertEqual(index.study(spec)["training"], ["monotone.x"])

    def test_positive_domain(self):
        spec = fixed([(["-1", "2"], "1"), ("3", "4")])
        r = index.study(spec)
        self.assertIsNone(r["models"]["monotone.x"]["training_threshold"]["factor_squared"])
        self.assertEqual(r["training"], [])
        check_report(r)

    def test_independent_all_pair_criterion(self):
        rng = Random(47)
        for _ in range(70):
            raw = [
                [list(map(str, sorted([rng.randint(1, 11) for _ in range(2)]))) for _ in range(2)]
                for _ in range(6)
            ]
            p = read(fixed(raw))
            for shape, (a, b) in SHAPES.items():

                def consistent(i, j, a=a, b=b):
                    t = i.right[0] / j.left[0]
                    if t >= 1 and b is None:
                        return t > 1 or i.lo <= j.hi
                    return (i.lo / j.hi) ** 2 <= t ** (b if t > 1 else a)

                ok = all(consistent(i, j) for i, j in product(p.train, repeat=2))
                self.assertEqual(solve(p, p.features, shape, p.train)["status"] == "witness", ok)

    def test_growing_gain_cycle(self):
        s = {
            "features": ["x"],
            "train": [
                ["a", "A", "1", "1"],
                ["b", "B", "2", "1"],
                ["c", "B", "3", "4"],
                ["d", "A", "4", "2"],
            ],
            "calibration": {"A": "1", "B": ["1/4", "2"]},
            "shapes": ["monotone"],
        }
        self.assertEqual(index.study(s | {"depth": 0})["training_unresolved"], ["monotone.x"])
        r = index.study(s | {"depth": 2})
        self.assertEqual(r["models"]["monotone.x"]["training"]["status"], "excluded")
        check_report(r)
        del s["calibration"]
        self.assertEqual(index.study(s)["training"], ["monotone.x"])

    def test_irrational_gain(self):
        s = fixed(
            [("1", "1"), ("2", "1")], calibration={"g": "1", "h": ["1", "2"]}, shapes=["root"]
        )
        s["train"][1][1] = "h"
        r = index.study(s)
        check_report(r)
        self.assertEqual(r["models"]["root.x"]["training"]["gains_squared"]["h"], "2")

    def test_anchor_and_hidden(self):
        s = fixed(
            [("1", "1"), ("2", "2")],
            probes=[["p", "g", "3", ["1", "5"]]],
            shapes=["monotone", "linear"],
        )
        before = index.study(s)
        after = index.observe(before, {"opened": {"p": "3"}})
        self.assertEqual(after["frozen"], ["linear.x"])
        self.assertEqual(after["joint"], ["monotone.x", "linear.x"])
        for k in before["training"]:
            self.assertEqual(
                before["models"][k]["forecast_squared"], after["models"][k]["forecast_squared"]
            )
        for v in ({"p": "8"}, {}, {"p": "3", "q": "2"}):
            with self.assertRaises(ValueError):
                index.observe(before, {"opened": v})
        with self.assertRaises(ValueError):
            index.observe(after, {"opened": {"p": "3"}})

    def test_signed_sources_and_intervals(self):
        spec = {
            "features": ["a", "b"],
            "ratios": {"b": "1/2"},
            "train": [["p", "A", "2", "-2", "1"], ["q", "A", "1", ["0", "4"], "2"]],
        }
        r = index.study(spec)
        check_report(r)
        self.assertIn("linear.a+b", r["training"])

    def test_minimum_and_refutations(self):
        s = {
            "features": ["x", "z"],
            "train": [["a", "g", "1", "0", "1"], ["b", "g", "1", "1", "3"]],
            "shapes": ["linear"],
            "ratios": {"z": ["0", "4"]},
            "minimize": "z",
            "rounds": 5,
        }
        r = index.study(s)
        m = r["models"]["linear.x+z"]["training_minimum"]
        self.assertEqual((m["excluded_through"], m["upper"]), ("15/8", "2"))
        check_report(r)
        m["obstruction"]["conflict"][0]["price"] = "0"
        with self.assertRaises(ValueError):
            check_report(r)

    def test_calibrated_pair_and_countermodel(self):
        specs = examples()
        for key in ("shared", "upper", "outer", "constant", "independent"):
            r = index.study(specs[key])
            check_report(r)
            self.assertEqual(bool(r["training"]), key != "shared")
        upper = index.study(specs["upper"])
        formula = next(iter(upper["models"].values()))["training_formula"]
        formula["weights"]["core"] = "1"
        with self.assertRaises(ValueError):
            check_report(upper)

    def test_support_transfer(self):
        s = examples()
        r = index.observe(index.study(s["trial"]), s["open"])
        check_report(r)
        self.assertEqual(len(r["training_minimal"]), 2)
        self.assertTrue(all(k.endswith("extraB") and "extraA" not in k for k in r["joint_minimal"]))
        self.assertEqual(
            next(
                iter(
                    r["models"][k]["missed"]
                    for k in r["joint_minimal"]
                    if k.startswith("transition")
                )
            ),
            ["r35"],
        )
        self.assertTrue(all(k.startswith("root.") for k in r["frozen"]))

    def test_workflow_bridge(self):
        s = ROOT / "examples/workflow/index.toml"
        trial = workflow.run(s, through="trial")
        self.assertNotIn("opened", trial["results"]["trial"]["input"])
        r = workflow.run(s, through="binsOpened", prior=trial)
        self.assertEqual(r["results"]["binsOpened"]["joint"], ["monotone.gbar", "transition.gbar"])
        with self.assertRaises(ValueError):
            index.from_implicit({"input": {"opened": {}}}, {})

    def test_audit(self):
        r = index.study(fixed([("1", "1"), ("2", "2")]))
        with tempfile.TemporaryDirectory() as name:
            f = Path(name) / "r.json"
            f.write_text(lab.encode(r))
            self.assertTrue(commands.replay_one(f)["ok"])
            changed = json.loads(f.read_text())
            changed["training"] = []
            f.write_text(lab.encode(changed))
            self.assertFalse(commands.replay_one(f)["ok"])

    def test_validation(self):
        spec = fixed([("1", "1"), ("2", "2")])
        for patch in (
            {"ratios": {"x": "0"}},
            {"optional": ["x"]},
            {"shapes": ["bad"]},
            {"depth": 5},
            {"calibration": {}},
            {"calibration": {"g": "0"}},
            {"rounds": 1},
            {"features": ["x", "x"]},
            {"minimize": "unknown"},
            {"probes": [["r2", "new", "1", "1"]]},
            {"train": [["p", "s", "1", "1"], ["p", "s", "3", "1"]]},
        ):
            with self.assertRaises(ValueError):
                index.study(copy.deepcopy(spec) | patch)
