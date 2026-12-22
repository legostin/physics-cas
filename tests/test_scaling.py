"""Scaling-law search, withheld labels, interval certificates, data and lab bridge."""

import json
import tomllib
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from unittest.mock import patch

from physics_cas import lab, scaling
from physics_cas.scaling_audit import audit, maximum
from physics_cas.scaling_laws import Law, Row, consensus, generate, read
from physics_cas.scaling_sample import limits, power
from physics_cas.scaling_search import study
from research.scaling_checks import CASES, RAW, ROOT, spec

ARCHIVE = ROOT / "reports/scaling"


def report(name):
    return json.loads((ARCHIVE / f"{name}.json").read_text())


class ScalingTests(unittest.TestCase):
    def test_release(self):
        for name in CASES:
            value = scaling.replay(ARCHIVE / f"{name}.json")
            self.assertEqual(value["input"], spec(name))
            self.assertEqual(
                scaling.certificate(value), (ROOT / f"examples/scaling/{name}.lean").read_text()
            )
            self.assertEqual(value, audit(value))
        self.assertEqual(value["sample_text"], RAW.read_text())

    def test_blind(self):
        data = spec("orbits")
        first = study(data)
        self.assertEqual(len(first["train"]["ranges"]), 9)
        self.assertEqual(first["tests"][0]["opened"], "far")
        self.assertEqual(first["tests"][0]["remaining"], [79])
        self.assertEqual(first["all"]["ranges"], {"79": ["4", "4"]})
        self.assertEqual(first["laws"][79]["dimension"], [-3, 1, 2])
        for r in data["pool"]:
            r[-1] = "333"
        other = study(data)
        self.assertEqual(first["tests"][0]["plan"], other["tests"][0]["plan"])
        self.assertEqual(other["all"]["ranges"], {})

    def test_resume(self):
        d = spec("orbits")
        d["probes"] = [row[:-1] for row in d.pop("pool")]
        start = study(d)
        with self.assertRaises(ValueError):
            scaling.follow(start, ["heavy=4", "heavy=4"])
        after = audit(scaling.follow(start, ["heavy=4"]))
        self.assertEqual(len(after["all"]["ranges"]), 1)
        self.assertEqual(len(start["input"]["probes"]), 3)
        start["input"]["error"] = "2"
        self.assertEqual(scaling.follow(start, ["heavy=4"])["input"]["train"][-1][-1], ["2", "8"])
        data = spec("fields") | {"probes": [["new", "5", "6", "4", "2"]]}
        update = audit(scaling.follow(study(data), ["new=13"]))
        self.assertEqual(update["tests"], [])
        self.assertEqual(update["all"]["ranges"], {"27": ["1", "1"]})

    def test_dimension_filter_and_export(self):
        f = report("fields")
        self.assertEqual(len(f["laws"]), 33)
        self.assertTrue(all(set(l["dimension"]) == {0} for l in f["laws"]))
        self.assertEqual(f["all"]["ranges"], {"27": ["1", "1"]})
        self.assertEqual(f["laws"][27]["powers"], [0, 2, 2, -2])
        for name, i, x in [
            ("fields", 27, "field"),
            ("orbits", 79, "mass"),
            ("galaxies", 150, "gbar"),
        ]:
            text = scaling.export(report(name), i, x)
            out = lab.experiment(tomllib.loads(text))
            self.assertEqual(out.report["search"]["functional_rank"], 1)
            if name == "galaxies":
                self.assertEqual(out.report, report("response"))
                self.assertEqual(
                    out.certificate(), (ROOT / "examples/scaling/response.lean").read_text()
                )
        with self.assertRaises(ValueError):
            scaling.export(f, 0, "field")

    def test_ranges_at_corners(self):
        row = Row("r", ((Q(1), Q(2)), (Q(3), Q(5))), (Q(4), Q(8)))
        for k, n, a in product((1, 3), (1, 2, 5), (0, 1, 2)):
            law = Law(k, n, 0, (a, -2), ())
            values = [law.rate(y, b, b**a / d**2) for b, d, y in product(*row.x, row.y)]
            self.assertEqual(law.limits(row, 1), (min(values), max(values)))
        # A single observation entirely below the baseline has no valid coefficient.
        x = Law(1, 2, 0, (0,), ())
        self.assertLess(x.limits(Row("r", ((Q(3), Q(4)),), (Q(1), Q(2))), 1)[1], 0)

    def test_consensus(self):
        items = [(0, 2), (2, 2), (1, 3), (4, 3), (1, 1), (2, 4)]
        self.assertEqual(consensus(items), (4, 2))
        self.assertEqual(maximum(items), 4)
        self.assertEqual(consensus([(2, 1)]), (0, None))
        for v in (-4001, -4000, -200, -1, 0, 10, 311):
            l, h = power(v)
            self.assertTrue(l**100 <= Q(10) ** (4000 + v) <= h**100)
            self.assertLessEqual(h - l, 1)
        law = Law(2, 1, 0, (1,), ())
        self.assertEqual(limits(law, ((0, 0), (0, 0))), ((0, 0), (0, 0)))

    def test_sample(self):
        data = report("galaxies")
        self.assertEqual(len(data["laws"]), 213)
        self.assertEqual(len(data["train"]["ranges"]), 14)
        self.assertEqual(len(data["all"]["ranges"]), 5)
        self.assertEqual(len(data["all"]["core"]), 5)
        self.assertEqual(len(data["all"]["restored_without"]["b01"]), 7)
        self.assertEqual(data["tests"][0]["plan"]["options"]["b01"]["worst"], [13, 13])
        self.assertEqual(data["sample"]["support"]["150"], [2077, 2077, {"ticks": [98, -34]}])
        self.assertEqual(data["sample"]["joint"]["150"][:2], [2051, 2051])
        self.assertLess(Q(data["threshold"]["through"]), Q("1.074"))
        self.assertGreater(Q(data["asymptotes"]["1/2,1"]["threshold"]["fails"]), Q("1.08"))

    def test_audit_without_search(self):
        with (
            patch("physics_cas.scaling_search.root", side_effect=AssertionError),
            patch("physics_cas.scaling_search.threshold", side_effect=AssertionError),
        ):
            audit(report("orbits"))
        galaxy = report("galaxies")
        for path, v in [
            (["laws", 0, "dimension"], [1]),
            (["train", "core"], []),
            (["all", "ranges", "150", 0], "0"),
            (["all", "rejected", "16"], [0, 0]),
            (["all", "restored_without", "b01"], []),
            (["threshold", "fails"], "1"),
            (["tests", 0, "plan", "selected"], "b03"),
            (["tests", 0, "remaining"], []),
            (["next", "options", "deep", "worst"], [0, 0]),
            (["asymptotes", "1/2,1", "threshold", "id"], 205),
            (["sample", "support", "150", 0], 2693),
        ]:
            with self.subTest(path=path):
                bad = deepcopy(galaxy)
                dest = bad
                for k in path[:-1]:
                    dest = dest[k]
                dest[path[-1]] = v
                with self.assertRaises(ValueError):
                    audit(bad)

    def test_invalid(self):
        for patch_data in [
            {"power": False},
            {"error": "0.9"},
            {"coefficient": [0]},
            {"factor": "0"},
            {"variables": ["a", "C", "b"]},
            {"units": [[0], [0, 1], [0]]},
            {"train": [["a", "0", "1", "1"]]},
            {"pool": [["a", "1", "1", "2"]]},
            {"pool": [["y", "1", "1", ["2", "3"]]]},
        ]:
            with self.assertRaises(ValueError):
                read(spec("orbits") | patch_data)
        with self.assertRaises(ValueError):
            generate(read(spec("orbits") | {"coefficient": [0, 0, 0]}))
