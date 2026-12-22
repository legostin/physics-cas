"""Sparse equation discovery, deterministic pre-measurement plans and obstructions."""

import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random
from unittest.mock import patch

from physics_cas import lab, repair
from physics_cas.repair_models import read
from research.repair_checks import accepted, continuous, reveal, spec


def simple(rows, test=None, degree=1):
    data = {
        "variables": ["x"],
        "units": [[0]],
        "target": [0],
        "powers": [[0, degree]],
        "series": [{"name": "train", "part": "train", "offset": False, "rows": rows}],
    }
    if test:
        data["series"].append({"name": "test", "part": "test", "offset": False, "rows": test})
    return data


def brute(rows):
    # Independent vertex enumeration of feasible points on zero-, one-
    # and two-column supports. The Vandermonde columns are pairwise independent.
    for count in range(3):
        models = []
        for ids in combinations(range(4), count):

            def points(ids=ids, count=count):
                if not ids:
                    yield ()
                    return
                for selected in combinations(rows, count):
                    for signs in product([-1, 1], repeat=count):
                        y = [r.residual + s * r.width for r, s in zip(selected, signs, strict=True)]
                        if count == 1:
                            yield (y[0] / selected[0].row[ids[0]],)
                        else:
                            (a, b), (c, d) = [(r.row[ids[0]], r.row[ids[1]]) for r in selected]
                            yield (
                                (d * y[0] - b * y[1]) / (a * d - b * c),
                                (a * y[1] - c * y[0]) / (a * d - b * c),
                            )

            if any(
                all(
                    abs(sum(r.row[j] * v for j, v in zip(ids, x, strict=True)) - r.y) <= r.width
                    for r in rows
                )
                for x in points()
            ):
                models.append(ids)
        if models:
            return set(models)
    return set()


class RepairTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.orbit = repair.study(spec("orbits"), ["u", "b"])
        cls.blind = repair.study(spec("blind"))
        cls.opened = repair.study(spec("doublets"))

    def test_independent_vertex_solver(self):
        rng = Random(33)
        for i in range(28):
            rows = [
                [f"x{x}", str(x), str(rng.randint(-5, 8)), str(rng.randint(0, 4))]
                for x in range(1, 5)
            ]
            data = simple(rows, degree=3)
            r = repair.audit(repair.study(data))
            self.assertEqual({tuple(m["ids"]) for m in r["models"]}, brute(read(data).train))

    def test_base_only_and_no_model(self):
        spec = simple([["a", "1", "3", "2"]], [["b", "2", "4", "0"]])
        spec["fixed"] = [["2", 1]]
        r = repair.audit(repair.study(spec))
        self.assertEqual(r["minimum"], 0)
        self.assertEqual(r["models"][0]["training"]["scale"], "1/2")
        self.assertEqual(r["models"][0]["hits"], 1)
        spec["series"][0]["rows"][0][-1] = "0"
        r = repair.audit(repair.study(spec | {"max_terms": 0}))
        self.assertIsNone(r["minimum"])
        self.assertTrue(repair.certificate(r))

    def test_all_pairs_required(self):
        data = simple([["a", "1", "1", "1"], ["b", "2", "2", "5"], ["c", "3", "5", "1"]])
        data["series"][0]["offset"] = True
        self.assertEqual(len(read(data).train), 3)
        r = repair.audit(repair.study(data))
        self.assertEqual(r["minimum"], 1)
        (m,) = r["models"]
        self.assertEqual(m["coefficients"][0]["range"], ["1", "3"])

    def test_positive_individual_negative_joint(self):
        data = simple([["a", "1", "3", "1"]], [["b", "1", "2", "0"], ["c", "1", "4", "0"]], 0)
        (m,) = repair.audit(repair.study(data))["models"]
        self.assertEqual(m["hits"], 0)
        self.assertTrue(all(row["possible"] for row in m["predictions"]))
        self.assertIn("conflict", m["joint"])

    def test_touching_intervals(self):
        data = simple([["a", "1", "2", "0"]], [["b", "2", "?", "1"]])
        r = repair.audit(repair.study(data))
        self.assertIsNone(r["plan"]["selected"])
        self.assertEqual(r["plan"]["options"]["test.b"]["worst"], 2)
        data["series"][1]["rows"][0][-1] = "9/10"
        self.assertEqual(repair.study(data)["plan"]["selected"], "test.b")

    def test_blind_reveal(self):
        blind = self.blind
        self.assertEqual(len(blind["library"]), 510)
        self.assertEqual(blind["plan"]["selected"], "DD8.A15-DD8.A14")
        self.assertTrue(all(m["joint"] is None for m in blind["models"]))
        opened = repair.observe(blind, reveal(spec("doublets"), ["DD8"]))
        self.assertEqual(accepted(opened), ["n^(-3)*(j+1/2)^(-1)*mu"])
        self.assertEqual(opened["plan"], self.opened["plan"])
        for rows in [["DD8.A14=1"], ["DD8.A15=9", "DD8.A15=7"], ["HP2.A29=4"]]:
            with self.assertRaises(ValueError):
                repair.observe(blind, rows)
        self.assertEqual(self.blind["input"], spec("blind"))

    def test_mass_power_depends_on_shift(self):
        permitted = []
        for k in range(-2, 4):
            span = continuous(spec("doublets"), k)["range"]
            if span:
                a, b = map(Q, span)
                self.assertEqual(a <= Q(1, 2) <= b, k == 1)
                permitted.append(k)
        self.assertEqual(permitted, [0, 1, 2])

    def test_orbit(self):
        r = self.orbit
        self.assertEqual([len(r["library"]), r["minimum"], len(r["forced"])], [18, 3, 3])
        self.assertEqual(r["models"][0]["training"]["point"], ["-1", "3", "-2"])
        self.assertEqual(r["models"][0]["hits"], 6)
        self.assertTrue(r["metric"]["compatible"])
        flow = lab.experiment(tomllib.loads(repair.export(r)))
        self.assertEqual(flow.report["search"]["functional_rank"], 1)
        broken = repair.study(spec("broken"), ["u", "b"])
        self.assertEqual(broken["models"][0]["hits"], 6)
        self.assertEqual(broken["metric"]["defect"], "Q**2*u**3")
        with self.assertRaises(ValueError):
            repair.export(broken)

    def test_audit_without_solver(self):
        with (
            patch("physics_cas.repair_fit.maximize", side_effect=AssertionError),
            patch("physics_cas.repair_fit.eliminate", side_effect=AssertionError),
        ):
            for r in (self.orbit, self.opened, self.blind):
                self.assertEqual(repair.audit(json.loads(lab.encode(r))), r)

    def test_tampering(self):
        for path, value in [
            (("models", 0, "predictions", 0, "frozen"), "0"),
            (("models", 0, "joint", "conflict"), {}),
            (("models", 0, "training", "dual"), {}),
            (("models", 0, "coefficients", 0, "proof", 1, "bound"), "0"),
            (("conflicts", 1, "weights"), {}),
            (("plan", "options", "DD8.A15-DD8.A14", "worst"), 1),
            (("search", 1, "accepted"), 7),
        ]:
            r = deepcopy(self.opened)
            item = r
            for key in path[:-1]:
                item = item[key]
            item[path[-1]] = value
            with self.assertRaises(ValueError):
                repair.audit(r)
        r = deepcopy(self.orbit)
        r["forced"][next(iter(r["forced"]))] = {}
        with self.assertRaises(ValueError):
            repair.audit(r)
        r = deepcopy(self.orbit)
        r["metric"]["candidate"] = "1"
        with self.assertRaises(ValueError):
            repair.audit(r)

    def test_input_guards(self):
        data = simple([["a", "0", "3", "0"]])
        for patch_data in [
            {"powers": [[-1, 1]]},
            {"units": [[1]], "shifts": [["1"]]},
            {"target": [1], "fixed": [["1", 0]]},
            {"order": True},
            {"max_terms": 6},
        ]:
            with self.assertRaises(ValueError):
                read(data | patch_data)
        for v in ("?", 2.0, "1+1"):
            data["series"][0]["rows"][0][-2] = v
            with self.assertRaises(ValueError):
                read(data)

    def test_cli(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            p = Path(d)
            file = str(p / "blind.json")
            out = str(p / "after.json")
            self.assertEqual(repair.main(["examples/repair/blind.toml", "--json", file]), 0)
            self.assertEqual(repair.main(["--audit", file]), 0)
            self.assertEqual(
                repair.main(
                    [
                        "--resume",
                        file,
                        "--read",
                        "DD8.A14=770859195701.8",
                        "--read",
                        "DD8.A15=770859252849.5",
                        "--json",
                        out,
                    ]
                ),
                0,
            )
            self.assertEqual(repair.main(["--replay", out]), 0)
            self.assertEqual(
                repair.main(
                    [
                        "examples/repair/broken.toml",
                        "--metric",
                        "u",
                        "b",
                        "--export",
                        str(p / "bad.toml"),
                    ]
                ),
                1,
            )
            self.assertFalse((p / "bad.toml").exists())
            with self.assertRaises(SystemExit):
                repair.main(["--resume", file, "--read", "DD8.A14=0", "--json", file])
