"""Exact rank, prediction, uncertainty and physical calibration regressions."""

import contextlib
import functools
import io
import json
import operator
import random
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import commands, latent, latent_lean, workflow
from physics_cas.latent_lp import merge
from physics_cas.latent_models import read
from research.latent_checks import LEAN, ROOT
from research.latent_corners import sparse, threshold
from research.latent_inputs import data, forecast, infer, sensitivity, synthetic

EX = ROOT / "examples/latent"
DATA = ROOT / "reports/latent"
FLOW = ROOT / "examples/workflow/latent.toml"


def saved(name):
    return json.loads((DATA / (name + ".json")).read_text())


def two(a, b):
    return {"axes": ["x", "y"], "rows": {"a": ["identity", a], "b": ["identity", b]}}


class CommonModels(unittest.TestCase):
    def test_rank(self):
        r = latent.study(two(["1", "2"], ["2", "4"]))
        self.assertEqual(r["minimal"], [[]])
        self.assertEqual(latent.study(two(["1", "2"], ["2", "5"]))["status"], "excluded")

    def test_endpoints(self):
        for err, expected in (("1", "possible"), ("0.999", "excluded")):
            r = latent.study(two(["1", "2"], ["2", ["5", err]]))
            self.assertEqual(r["status"], expected)

    def test_shared_measurement_cannot_split(self):
        r = two(["1", "1"], ["0", "1"])
        r["frames"] = {"corr": [["1", "1"], ["0", "1"]]}
        r["rows"]["b"] = ["corr", [["0", "100"], "1"]]
        self.assertEqual(latent.study(r)["status"], "excluded")
        self.assertEqual(
            latent.study(two(["1", "1"], [["0", "100"], ["1", "100"]]))["status"], "possible"
        )

    def test_independent_corners(self):
        rng = random.Random(6283)
        for _ in range(30):
            blocks = []
            for _ in range(3):
                blocks.append([(rng.randrange(-6, 7), rng.randrange(3)) for _ in range(3)])
            raw = {
                "axes": ["a", "b", "c"],
                "frames": {"mix": [["1", "2", "0"], ["0", "-1", "3"], ["1", "0", "0"]]},
                "rows": {
                    k: ["mix", [[str(v), str(e)] for v, e in line]]
                    for k, line in zip("pqr", blocks, strict=True)
                },
            }
            vals = []
            for signs in product((-1, 1), repeat=9):
                a, b, c, d, e, f, g, h, i = [
                    v + s * w
                    for (v, w), s in zip(
                        functools.reduce(operator.iadd, blocks, []), signs, strict=True
                    )
                ]
                vals.append(a * (e * i - h * f) + b * (f * g - d * i) + c * (d * h - e * g))
            self.assertEqual(latent.study(raw)["status"] == "possible", min(vals) <= 0 <= max(vals))

    def test_local_terms(self):
        r = latent.study(two(["1", "0"], ["0", "1"]) | {"local": ["a", "b"], "terms": 1})
        self.assertEqual(r["minimal"], [["on_a"], ["on_b"]])

    def test_fits_adhere_to_data(self):
        r = saved("sparse")
        p = read(r["input"])
        for trial in r["trials"]:
            if "model" not in trial:
                continue
            m = trial["model"]
            for row in p.rows:
                vals = m["rows"][row.name]
                y = list(map(Q, vals["readings"]))
                self.assertTrue(
                    all(abs(v - c) <= e for v, (c, e) in zip(y, row.values, strict=True))
                )
                for j, z in enumerate(row.project(y)):
                    residual = sum(
                        Q(c) * Q(b[j]) for c, b in zip(vals["loading"], m["basis"], strict=True)
                    )
                    expected = sum(
                        Q(row.name == k[3:]) * Q(x) for k, x in m["coefficients"].items()
                    )
                    self.assertEqual(z, residual + expected * Q(m["profile"][j]))

    def test_no_zero_direction(self):
        r = two(["1", "0"], ["0", "1"]) | {
            "effects": {"zero": {"a": "0", "b": "0"}},
            "always": ["zero"],
        }
        self.assertEqual(latent.study(r)["status"], "excluded")

    def test_bad_frame(self):
        for frame in [[["0", "0"]], [["1"]], []]:
            with self.assertRaises(ValueError):
                latent.study(two(["1", "0"], ["0", "1"]) | {"frames": {"x": frame}})

    def test_bad_domains(self):
        for v in (
            {"terms": True},
            {"axes": ["x"]},
            {"local": ["bad"]},
            {"target": "x"},
            {"always": ["z"]},
            {"other": 2},
            {"effects": {"x": {"a": "1"}}},
        ):
            with self.assertRaises(ValueError):
                latent.study(two(["1", "0"], ["0", "1"]) | v)
        with self.assertRaises(ValueError):
            latent.study(two(["0", ["1", "-1"]], ["1", "1"]))


class Forecasts(unittest.TestCase):
    def test_interior_gap(self):
        raw = two([["0", "1"], "1"], ["1", "?"])
        r = latent.study(raw)
        self.assertEqual(r["ranges"], [[None, "-1"], ["1", None]])
        for value, status in [("0", "excluded"), ("-1", "possible"), (["0", "1"], "possible")]:
            self.assertEqual(latent.observe(r, {"reading": value})["status"], status)

    def test_blind_all_values(self):
        r = latent.study(two(["1", "0"], ["?", "0"]))
        self.assertEqual(r["ranges"], [[None, None]])
        self.assertEqual(latent.observe(r, {"reading": "9999"})["status"], "possible")

    def test_irrelevant_entry_but_conflict(self):
        r = two(["1", "0"], ["0", "1"])
        r["rows"]["c"] = ["identity", ["?", "0"]]
        self.assertEqual(latent.study(r)["status"], "excluded")

    def test_uncertain_frame_prediction(self):
        r = two(["1", "2"], ["0", "0"])
        r["frames"] = {"f": [["1", "1"], ["0", "1"]]}
        r["rows"]["b"] = ["f", ["?", ["3", "0.1"]]]
        self.assertEqual(latent.study(r)["ranges"], [["29/10", "31/10"]])

    def test_interval_union(self):
        self.assertEqual(merge([["2", "3"], [None, "2"], ["4", None]]), [[None, "3"], ["4", None]])

    def test_single_holdout(self):
        with self.assertRaises(ValueError):
            latent.study(two(["?", "0"], ["?", "1"]))
        with self.assertRaises(ValueError):
            latent.observe(saved("control"), {"reading": "?", "leak": 1})

    def test_generated_terms(self):
        raw, answer = synthetic()
        before = latent.study(raw)
        self.assertEqual(len(before["trials"]), 7)
        self.assertEqual(len(before["minimal"]), 3)
        after = latent.observe(before, answer)
        self.assertEqual(after["minimal"], [["p_q1_v1"]])
        self.assertEqual(raw["rows"]["s5"][1][-1], "?")
        r = latent.observe(after, {"profile": ["1", "-1", "2"], "target": "p_q1_v1"})
        lo, hi = map(Q, r["ranges"][0])
        self.assertTrue(lo < 1 < hi and hi - lo < Q(1, 300))

    def test_bad_generator(self):
        for extra in ({"degree": 7}, {"features": {"x": {}}}):
            raw, _ = synthetic()
            raw["generate"].update(extra)
            with self.assertRaises(ValueError):
                latent.study(raw)

    def test_selection_cannot_use_control(self):
        r = latent.study(two(["1", "0"], ["0", "1"]) | {"local": ["a", "b"], "terms": 1})
        with self.assertRaises(ValueError):
            latent.observe(r, {"profile": ["1", "1"], "target": "on_a"})


class PhysicalCalibration(unittest.TestCase):
    def test_blind_profile(self):
        raw = two(["1", "0"], ["2", "0"]) | {
            "local": ["b"],
            "terms": 1,
            "profile": ["1", "0"],
            "target": "on_b",
        }
        r = latent.study(raw)
        self.assertEqual(r["trials"][0]["ranges"], [["0", "0"]])
        self.assertEqual(r["ranges"], [[None, None]])

    def test_fixed_response(self):
        raw = two(["1", "0"], ["2", "3"]) | {
            "local": ["b"],
            "always": ["on_b"],
            "profile": ["0", "-1"],
            "target": "on_b",
        }
        self.assertEqual(latent.study(raw)["ranges"], [["-3", "-3"]])
        self.assertEqual(latent.study(raw | {"profile": ["1", "0"]})["status"], "excluded")

    def test_uncertain_electronic_factor(self):
        r = two(["1", "0"], ["2", "3"]) | {
            "effects": {"x": {"a": "0", "b": ["2", "1"]}},
            "always": ["x"],
            "profile": ["0", "1"],
            "target": "x",
        }
        self.assertEqual(latent.study(r)["ranges"], [["1", "3"]])

    def test_radius(self):
        # First column is fixed zero. x=(1,2) must become proportional to (1,1).
        r = two(["0", "1"], ["0", "1"]) | {
            "effects": {"x": {"a": "1", "b": "2"}},
            "always": ["x"],
            "anchor": "x",
        }
        self.assertEqual(latent.study(r)["radius"], "1/3")
        r["rows"]["a"][1][1] = "-1"
        self.assertEqual(latent.study(r)["status"], "no_subunit_fit")

    def test_bad_anchor(self):
        r = two(["0", "1"], ["0", "1"]) | {
            "effects": {"x": {"a": "1", "b": "2"}},
            "always": ["x"],
            "anchor": "x",
        }
        for patch in (
            {"local": ["a", "b"]},
            {"profile": ["1", "0"]},
            {"target": "x"},
            {"always": []},
        ):
            with self.assertRaises(ValueError):
                latent.study(r | patch)

    def test_ratio(self):
        r = two(["0", "1"], ["0", "2"]) | {
            "local": ["a", "b"],
            "always": ["on_a", "on_b"],
            "anchor": "on_a",
            "target": "on_b",
        }
        self.assertEqual(latent.study(r)["ranges"], [["2", "2"]])


class RealInputs(unittest.TestCase):
    def test_mass_ratios(self):
        p = read(data())
        mass = p.rows[0]
        y, e = mass.values[0]
        self.assertEqual(y - e, 10**12 * (1 / Q("0.976715921753") - 1))

    def test_raw_forecast_and_radius(self):
        independent = threshold()
        self.assertEqual(independent["radius"], latent.study(sensitivity())["radius"])
        r, ans = forecast()
        before = latent.study(r)
        signal = next(t for t in before["trials"] if t["effects"] == ["light"])
        self.assertEqual(signal["ranges"], [independent["forecast"]])
        self.assertEqual(latent.observe(before, ans)["status"], "excluded")

    def test_retained_triples(self):
        self.assertEqual(sparse(1), [])
        self.assertEqual(sparse(3), [["nm467", "nm507", "nm578"]])

    def test_theory_stress(self):
        self.assertEqual(latent.study(infer(3))["status"], "excluded")
        lo, hi = map(Q, latent.study(infer(4))["ranges"][0])
        self.assertTrue(24 < lo < 25 < hi < 27)

    def test_cli(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            p = Path(tmp) / "r.json"
            self.assertEqual(latent.main([str(EX / "control.toml"), "--json", str(p)]), 0)
            self.assertTrue(commands.replay_one(p)["ok"])
            self.assertEqual(latent.main(["--audit", str(p)]), 0)
            self.assertEqual(latent.main(["--resume", str(p), "--read", str(EX / "read.toml")]), 0)

    def test_workflow(self):
        before = workflow.run(FLOW, "forecast")
        self.assertEqual(
            workflow.run(FLOW, prior=before),
            json.loads((ROOT / "reports/workflow/latent.json").read_text()),
        )

    def test_reject_tampering(self):
        r = saved("threshold")
        r["trials"][0]["model"]["normal"][0] = "0"
        with self.assertRaises(ValueError):
            latent_lean.certificate(r)

    def test_lean_sources(self):
        for k in LEAN:
            self.assertEqual(latent_lean.certificate(saved(k)), (EX / (k + ".lean")).read_text())
