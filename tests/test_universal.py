"""Cross-system projection, train/test separation and exact shape optima."""

import json
import random
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from physics_cas.lab import encode
from physics_cas.scaling_laws import Law, Row
from physics_cas.universal import (
    audit,
    certificate,
    curve_csv,
    replay,
    selected,
    transfer,
)
from physics_cas.universal_audit import direct_edges
from physics_cas.universal_fit import System, project, restrict, section
from physics_cas.universal_search import MODES, describe, parse, run, sweep
from physics_cas.universal_shape import cycle, matrix, solve
from research.universal_checks import ROOT, spec


def shapes():
    # At three x values, agreement would require B=2A, C=2B and A=2C.
    data = [
        [("1", "2"), ("10000", "10000")],
        [("1", "1"), ("100", "200")],
        [("100", "100"), ("10000", "20000")],
    ]
    return {
        "variables": ["x", "y"],
        "units": [[1], [1]],
        "power": 1,
        "order": 1,
        "transition": 1,
        "shapes": ["monotone", "bounded", "baseline"],
        "system": [
            {
                "name": name,
                "part": "train",
                "calibration": ["1", ["1/4", "4"]],
                "rows": [["a", *rows[0]], ["b", *rows[1]]],
            }
            for name, rows in zip("ABC", data, strict=True)
        ],
    }


class UniversalTests(unittest.TestCase):
    def test_shared_and_separate(self):
        r = audit(run(spec("calibration")))
        self.assertEqual(selected(r, "shared"), (3, "1"))
        d = r["details"]["3"]
        self.assertEqual(d["shared"]["passed_train"], ["reference", "both_scales"])
        self.assertEqual(d["shared"]["passed_test"], ["new"])
        self.assertEqual(d["shared"]["constants"], 2)
        self.assertEqual(d["shared"]["intervals"]["changed"], ["2", "2"])
        self.assertNotIn("drift", d["shared"]["intervals"])
        self.assertIn("drift", d["independent"]["passed_test"])
        self.assertNotIn("both_scales", d["fixed"]["intervals"])

    def test_freeze(self):
        src = run(spec("central"))
        target = spec("target")
        combined = audit(transfer(src, target))
        self.assertEqual(len(src["input"]["system"]), 2)
        self.assertEqual(len(src["laws"]), 105)
        self.assertEqual(src["selection"]["shared"]["train_ties"], [31])
        for mode in MODES:
            self.assertEqual(selected(src, mode), selected(combined, mode))
        self.assertEqual(combined["details"]["31"]["shared"]["passed_test"], ["electric"])
        self.assertEqual(combined["details"]["31"]["fixed"]["passed_test"], [])
        # Replacing test data may change pooled fit and the frozen success count.
        target["system"][0]["rows"][0][-1] = "100"
        again = transfer(src, target)
        self.assertEqual(selected(again, "shared"), (31, "1"))
        self.assertEqual(again["laws"][31]["shared"]["frozen"], 0)
        for change in ({"part": "train"}, {"name": "gravity"}):
            bad = spec("target")
            bad["system"][0].update(change)
            with self.assertRaises(ValueError):
                transfer(src, bad)
        with self.assertRaises(ValueError):
            transfer(src, target | {"units": [[0]] * 3})

    def test_no_feasible_law(self):
        s = spec("central")
        for system in s["system"]:
            system["rows"] = [["first", "1", "1", "1"], ["second", "1", "1", "2"]]
        r = audit(run(s))
        self.assertEqual(selected(r, "shared"), (None, None))
        self.assertIn("theorem constraints", certificate(r))

    def test_ties_and_isolated_endpoint(self):
        a, b, c, d = map(Q, range(4))
        bands = {"a": (a, b), "b": (b, c), "c": (d, d), "d": (d, d)}
        self.assertEqual(sweep(bands), (2, [(b, b), (d, d)]))
        result = describe(bands | {"test": (b, c)}, set(bands), True)
        self.assertEqual(result["point"], "1")
        self.assertEqual(result["test_range"], [0, 1])
        self.assertEqual(result["constants"], 2)
        self.assertEqual(describe({"a": (a, d), "t": (b, c)}, {"a"})["test_range"], [0, 1])

    def test_lazy_cuts_agree_with_all_pairs(self):
        gen = random.Random(30)
        for _ in range(300):
            low, high = [
                [(gen.randrange(1, 18), gen.randrange(13), gen.randrange(1, 9)) for j in range(5)]
                for k in range(2)
            ]
            interval = Q(1, 4), Q(4)
            u, v, cuts = section(low, high, *interval)
            self.assertLessEqual(len(cuts), 2)
            a, b, _ = section(low, high, *interval, cuts)
            l, h = interval
            for pair in product(range(-1, 5), range(5)):
                l, h = restrict(l, h, low, high, pair)
                if l > h:
                    break
            for x, y in ((u, v), (a, b)):
                self.assertEqual((x, y) if x <= y else None, (l, h) if l <= h else None)

    def test_multiaxis_gain_with_negative_power(self):
        # For a single independent box check both endpoints by all corners.
        scale = ((Q(1, 2), Q(3)), (Q(1, 3), Q(2)), (Q(1), Q(2)))
        row = Row("r", ((Q(1), Q(2)), (Q(2), Q(3))), (Q(10), Q(12)))
        for a, k, n in [(3, 1, 2), (1, 2, 3), (0, 1, 1), (-1, 2, 0)]:
            law = Law(k, n, 0 if n else None, (a, -1), (1,))
            values = []
            for s, t, d, x, b, y in product(*scale, *row.x, row.y):
                values.append(law.rate(d * y, s * x, (s * x) ** a / (t * b)) ** (n or 1))
            bands, _ = project(law, System("s", "train", scale, (row,)), Q(1))
            self.assertEqual(bands[1], (min(values), max(values)))
            self.assertEqual(bands[1], bands[2])

    def test_three_way_conflict(self):
        r = run(shapes())
        with patch("physics_cas.universal_shape.solve", side_effect=AssertionError):
            audit(r)
        m = r["shapes"]["monotone"]
        self.assertEqual((m["size"], m["extra"]), (2, 1))
        self.assertEqual(len(m["cycles"][0]), 3)
        self.assertEqual(len(curve_csv(r, "monotone").splitlines()), 4)
        for change in (
            {"cycles": [], "extra": 0},
            {"tree": None, "visits": 1},
            {"gains": {"0": "9", "1": "1"}},
            {"size": 3},
            {"cycles": [[0, 1]]},
        ):
            broken = deepcopy(r)
            broken["shapes"]["monotone"].update(change)
            with self.assertRaises(ValueError):
                audit(broken)

    def test_small_random_against_exhaustive_cycles(self):
        gen = random.Random(31)
        for _ in range(12):
            s = shapes()
            for extra in "DE":
                s["system"].append(s["system"][0] | {"name": extra})
            for sys in s["system"]:
                sys["rows"] = [
                    [k, str(gen.randint(1, 9)), [str(gen.randint(1, 7)), str(gen.randint(7, 14))]]
                    for k in "ab"
                ]
            _, _, systems = parse(s)
            for mode in s["shapes"]:
                bounds, w = matrix(systems, Q(1), mode)
                direct = direct_edges(systems, Q(1), mode)
                nodes = range(5)
                for i, j in product(nodes, repeat=2):
                    self.assertEqual(w[i][j], direct(i, j))
                forbidden = [
                    set(c) for n in range(1, 6) for c in permutations(nodes, n) if cycle(w, c) < 1
                ]
                size = max(
                    n
                    for n in range(6)
                    for ids in combinations(nodes, n)
                    if not any(c <= set(ids) for c in forbidden)
                )
                self.assertEqual(solve(bounds, w)["size"], size)
            audit(run(s))

    def test_reject_unverified_reports(self):
        r = run(spec("calibration"))
        with TemporaryDirectory() as tmp:
            p = Path(tmp) / "report.json"
            p.write_text(encode(r))
            self.assertEqual(replay(p), r)
            r["laws"][3]["shared"]["train"] = 99
            p.write_text(encode(r))
            with self.assertRaises(ValueError):
                replay(p)
            with self.assertRaises(ValueError):
                audit(r)
        r = run(spec("calibration"))
        r["laws"][3]["cuts"] = "- - - - -"
        with self.assertRaises(ValueError):
            audit(r)

    def test_input_guards(self):
        for change in (
            {"calibration": ["2", "1"]},
            {"calibration": [["1", "2"], "1"]},
            {"rows": [["r", ["1", "3"], "1"]]},
            {"part": "hidden"},
        ):
            s = shapes()
            s["system"][0].update(change)
            with self.assertRaises(ValueError):
                run(s)

    def test_archived_results(self):
        r = json.loads((ROOT / "reports/universal/rotation.json").read_text())
        audit(r)
        self.assertEqual((len(r["laws"]), selected(r, "shared")[0]), (213, 16))
        self.assertEqual([r["laws"][16][m]["joint"] for m in MODES], [40, 84, 96])
        self.assertEqual(r["laws"][16]["shared"]["test_range"], [59, 60])
        self.assertEqual(
            {k: v["size"] for k, v in r["shapes"].items()},
            {"monotone": 95, "bounded": 93, "baseline": 93},
        )
        self.assertEqual(certificate(r), (ROOT / "examples/universal/rotation.lean").read_text())
