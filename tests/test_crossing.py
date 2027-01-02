import json
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product

from physics_cas import (
    commands,
    crossing,
    crossing_lean,
    group_bands,
    jet_schedule,
    lab,
    workflow,
)
from research.crossing_checks import OBSERVATIONS, archived
from research.crossing_inputs import CASES, EX, FLOW, OUT, load, read, recipe, schedule


def actual(name):
    parent, data, _ = CASES[name]
    return crossing.observe(actual(parent), data) if parent else crossing.study(data)


class Bands(unittest.TestCase):
    def test_minimum_against_all_pairs(self):
        for values in product(((-2, -2), (-1, 0), (-1, 3), (1, 2), (2, 2)), repeat=3):
            for keys in ((1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 3)):
                for fixed in ({}, {1: Q(-1, 2)}, {1: Q(2), 3: Q(-1)}):
                    exact = Q(0)
                    for i, (a, b) in enumerate(values):
                        if keys[i] in fixed:
                            y = fixed[keys[i]]
                            exact = max(exact, a - y, y - b)
                        for j, (_, d) in enumerate(values):
                            if keys[i] == keys[j]:
                                exact = max(exact, Q(a - d, 2))
                    proof = group_bands.solve(keys, values, fixed)
                    self.assertEqual(group_bands.certify(keys, values, fixed, proof), exact)

    def test_proof_both_directions(self):
        r = actual("retry")
        self.assertEqual(r["window"], {"closed": "1/2", "open": "3/4"})
        for c in crossing.CUTS:
            for k, val in (("radius", "1/8"), ("values", []), ("support", [False])):
                edit = deepcopy(r)
                edit["proof"][c][k] = val
                with self.assertRaises(ValueError):
                    crossing.audit(edit)
        for k, val in (("window", None), ("status", "excluded"), ("slack", "1"), ("extra", 1)):
            with self.assertRaises(ValueError):
                crossing.audit(r | {k: val})


class Observations(unittest.TestCase):
    def test_boundaries_and_unseen(self):
        r = actual("predict")
        self.assertEqual(len(r["missing"]), 6)
        self.assertEqual(r["if_pair"]["xz"], ["0", "0"])
        self.assertEqual(r["motion_limit"], "3/2")
        self.assertIsNone(r["window"])
        for name, (_, _, status) in CASES.items():
            row = crossing.audit(actual(name))
            self.assertEqual(row["status"], status)
        self.assertEqual(actual("open")["window"], {"closed": "0", "open": "3/4"})
        self.assertEqual(actual("oblique")["window"], {"closed": "0", "open": "3/2"})
        self.assertIsNone(actual("edge")["if_pair"])
        self.assertEqual(actual("repair")["status"], "excluded")
        self.assertEqual(actual("null")["missing"], [])

    def test_disagree_on_background(self):
        r = actual("predict")
        row = crossing.observe(r, read({"xz": -1}, {"xz": 1}))
        self.assertEqual(row["status"], "inconsistent")
        self.assertIsNone(row["window"])
        self.assertEqual(crossing.observe(row, {"slack": 1})["status"], "forecast")

    def test_cartesian_components(self):
        r = actual("cross")
        self.assertEqual(r["window"], {"closed": "0", "open": "1/2"})
        bands = [(k, s, x) for k, z, s, x, _, _ in r["bands"] if z == "re"]
        self.assertIn(("plus", "1", "0"), bands)
        self.assertIn(("minus", "1", "5"), bands)
        self.assertIn(("zz", "0", "-8/3"), bands)
        self.assertEqual(actual("front")["status"], "motion_open")
        self.assertEqual(actual("fixed")["status"], "motion_open")

    def test_imaginary_data_can_be_decisive(self):
        r = actual("oblique")
        self.assertEqual(r["proof"]["plus"]["radius"], "3/2")
        self.assertEqual(r["proof"]["pure"]["radius"], "3")
        self.assertNotIn("yz.im", r["missing"])
        self.assertEqual(crossing.observe(r, {"slack": "1.5"})["status"], "motion_open")

    def test_bad_data(self):
        for data in (
            None,
            {},
            read(),
            read({}),
            read({"plus": 0}),
            read({"u": 1, "minus": 2}),
            read({"zz": False}),
            read({"zz": {"im": None}}),
            read({"xz": [3]}),
            read({"xz": [1, [3, 2]]}),
            read({"yz": {"min": 1}}),
            read({"zz": 0.1}),
            read({"zz": "x"}),
            read({"zz": 1}) | {"slack": -1},
            read({"x": 1}),
            read({"u": 0, "v": 1, "electric": []}),
            read({"magnetic": []}),
            read({"u": 0, "v": 0, "electric": [[1, 0, 0], [0, 2, 0], [0, 0, 3]]}),
            read({"u": 1, "v": 2, "electric": [[0] * 3] * 3, "xz": 2}),
            schedule(1, 1, {"u": 0}),
            schedule(0, 1, {"u": 0, "v": 1}),
            schedule(2, 1, {"u": 1, "v": 1, "order": -1}),
            schedule(2, 1, {"u": 1, "v": 1, "order": True}),
            schedule(1, 1, {"u": 1, "v": 0, "mystery": 2}),
        ):
            with self.subTest(data=data), self.assertRaises(ValueError):
                crossing.study(data)
        for name, extra in (
            ("start", {}),
            ("predict", {"readings": []}),
            ("full", {"slack": 0}),
            ("full", {"probes": []}),
        ):
            with self.assertRaises(ValueError):
                crossing.observe(actual(name), extra)


class Schedules(unittest.TestCase):
    def test_equal_coverage(self):
        self.assertEqual(actual("gap")["axes"], actual("repeat")["axes"])
        self.assertEqual(actual("gap")["axes"]["v"]["missing"], 1)
        self.assertEqual(actual("finish")["axes"]["v"]["missing"], 0)
        self.assertEqual(len(actual("both")["counterexamples"]), 2)
        self.assertEqual(actual("full")["counterexamples"], [])

    def test_normalization_and_visible_difference(self):
        for name in ("partial", "gap", "both"):
            row = actual(name)
            for c in row["counterexamples"]:
                a = row["axes"][c["unresolved"]]
                term = a["blind_term"]
                self.assertFalse(term["degree"] > a["degree"])
                self.assertEqual(sum(n for _, n in term["factors"]), term["degree"])
                for x, _ in a["sites"]:
                    self.assertEqual(jet_schedule.value(term, x), 0)
                self.assertEqual(4 + jet_schedule.value(term, c["distinguishing_site"]), 5)
                extra = a["additional"]
                edit = {"probes": [{c["unresolved"]: extra["site"], "order": extra["order"]}]}
                new = crossing.observe(row, edit)
                self.assertEqual(new["axes"][c["unresolved"]]["missing"], 0)

    def test_modified_witness(self):
        r = actual("partial")
        r["axes"]["v"]["blind_term"]["factors"][0][1] = 100
        with self.assertRaises(ValueError):
            crossing.audit(r)


class Archive(unittest.TestCase):
    def test_registry(self):
        self.assertEqual(commands.engine("crossing"), crossing)
        self.assertEqual(commands.FORMATS[crossing.FORMAT], "crossing")
        self.assertEqual(FLOW.read_text(), recipe())
        self.assertEqual(workflow.replay(OUT.parent / "workflow/crossing.json"), workflow.run(FLOW))

    def test_examples(self):
        for name, (_, data, _) in CASES.items():
            row = actual(name)
            self.assertEqual(load(name), data)
            path = OUT / f"{name}.json"
            self.assertEqual(path.read_text(), lab.encode(row))
            self.assertEqual(crossing.replay(path), row)
            lean = crossing_lean.certificate(row)
            self.assertEqual(lean, (EX / f"{name}.lean").read_text())
            for theorem in crossing_lean.LEMMAS:
                self.assertIn(f"#print axioms {theorem}", lean)

    def test_streams(self):
        for name in OBSERVATIONS:
            row = json.loads((OUT / f"{name}.json").read_text())
            archived(name, row)
            for field in ("stream", "theorem", "sources", "verified", "axioms"):
                altered = dict(row)
                altered[field] = {}
                with self.assertRaises((RuntimeError, ValueError, TypeError)):
                    archived(name, altered)
