"""Joint forecast feasibility, optimal decisions, exact witnesses and replay."""

import contextlib
import io
import json
import random
import tempfile
import unittest
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from physics_cas import campaign, campaign_lean, commands, latent, workflow
from physics_cas.campaign_models import compile_models, parse
from research.campaign_checks import LEAN, ROOT
from research.campaign_corners import check_polygons
from research.campaign_inputs import inputs, readings, triangle, ytterbium
from research.latent_inputs import synthetic

EX = ROOT / "examples/campaign"
DATA = ROOT / "reports/campaign"
FLOW = ROOT / "examples/workflow/campaign.toml"


def saved(name):
    return json.loads((DATA / (name + ".json")).read_text())


def points(*values):
    return {
        "budget": 1,
        "axes": ["x"],
        "probes": {"a": {"error": "1", "weights": {"x": "1"}}},
        "clouds": {f"p{i}": [[str(v)]] for i, v in enumerate(values)},
    }


def masked():
    return {
        "budget": 2,
        "latent": {
            "axes": ["x", "y"],
            "rows": {
                "a": ["identity", ["1", "1"]],
                "b": ["identity", ["?", "2"]],
                "c": ["identity", ["?", "4"]],
            },
        },
        "probes": {k: {"error": "1/10", "weights": {k: "1"}} for k in ("b", "c")},
    }


def observed(spec, **values):
    return campaign.study(spec | {"observed": values})


class Selection(unittest.TestCase):
    def test_closed_boundary(self):
        for x, status in (("2", "ambiguous"), ("2.0000001", "separable"), ("1.9", "ambiguous")):
            r = campaign.study(points(0, x))
            self.assertEqual(r["status"], status)
            self.assertEqual(Q(r["plan"]["critical"]), Q(x) / 2)
        self.assertEqual(observed(points(0, 2), a="1")["active"], [0, 1])

    def test_rank_cheap_experiment(self):
        spec = points(0, 1, 7)
        spec["budget"] = 3
        spec["probes"]["z"] = {"cost": 3, "weights": {"x": "1"}, "error": "1/10"}
        r = campaign.study(spec)
        self.assertEqual(r["plan"]["selected"], ["z"])
        self.assertEqual(r["priorities"][0]["model"], 2)
        self.assertEqual(r["priorities"][0]["probes"], ["a"])

    def test_no_experiment(self):
        self.assertEqual(campaign.study(points(1, 3) | {"budget": 0})["status"], "exhausted")

    def test_more_than_pairwise(self):
        r = campaign.study(triangle())
        self.assertEqual([p["worst"] for p in r["plans"]], [3, 3, 2])
        chosen = r["plans"][-1]
        self.assertEqual(chosen["separated"], 0)
        self.assertEqual(len(chosen["survivors"]), 3)
        self.assertEqual(chosen["tests"][-1]["cases"][0]["scale"], "3/2")
        for t in chosen["tests"][:3]:
            obs = t["cases"][0]["common"]
            self.assertEqual(observed(triangle(), **obs)["active"], t["models"])

    def test_random_point_sets(self):
        rng = random.Random(761)
        for _ in range(14):
            pairs = [(rng.randint(-4, 4), rng.randint(-4, 4)) for _ in range(4)]
            spec = triangle() | {
                "clouds": {f"k{i}": [list(map(str, v))] for i, v in enumerate(pairs)}
            }
            for probe in spec["probes"].values():
                probe["error"] = "1"
            r = campaign.study(spec)
            for plan in r["plans"]:
                indices = ["xy".index(k) for k in plan["probes"]]
                # Independently enumerate integer lattice observations. All
                # input boxes have integer corners, so every overlap has one.
                counts = {}
                for x in range(-5, 6):
                    for y in range(-5, 6):
                        counts[x, y] = sum(
                            all(abs(v[j] - (x, y)[j]) <= 1 for j in indices) for v in pairs
                        )
                self.assertEqual(plan["worst"], max(counts.values()))
                radii = sorted(
                    max(Q(abs(a[j] - b[j]), 2) for j in indices) for a, b in combinations(pairs, 2)
                )
                self.assertEqual(plan["scales"], list(map(str, radii)))

    def test_convex_combinations(self):
        spec = points(0, 4)
        spec["clouds"]["p0"].append(["8"])
        self.assertEqual(campaign.study(spec)["plan"]["critical"], "0")

    def test_drift_and_followup(self):
        s = points(0, 6)
        s["budget"] = 2
        s["probes"]["a"]["drift"] = {"base": "1"}
        s["probes"]["zero"] = {"weights": {}, "drift": {"base": "1"}, "error": "1"}
        r = campaign.study(s | {"denominator": 2})
        self.assertEqual(r["plan"]["critical"], "3/2")
        self.assertEqual(r["simplified"][0]["weights"], {"a": "-1", "zero": "1"})
        self.assertEqual([p["worst"] for p in r["plans"]], [2, 2, 1])
        first = campaign.observe(r, {"readings": {"a": "9"}})
        self.assertEqual(first["plan"]["selected"], ["zero"])
        self.assertEqual(first["remaining"], 1)
        self.assertEqual(campaign.observe(first, {"readings": {"zero": "3"}})["active"], [1])
        self.assertEqual(
            campaign.observe(first, {"readings": {"zero": "100"}})["status"], "rejected"
        )

    def test_rounding_destroys_drift_cancellation(self):
        s = points(0, 6)
        s["probes"]["a"]["drift"] = {"base": "1"}
        s["probes"]["zero"] = {"weights": {}, "drift": {"base": "3"}, "error": "1"}
        r = campaign.study(s | {"budget": 2, "denominator": 1})
        self.assertEqual(r["status"], "separable")
        self.assertFalse(r["simplified"][0]["separates"])
        self.assertTrue(r["simplified"][0]["unbounded"])

    def test_no_duplicate_reading(self):
        r = observed(points(0, 6), a="2")
        for bad in ({"readings": {"a": "2"}}, {"readings": {"unknown": "0"}}, {"readings": {}}, {}):
            with self.assertRaises(ValueError):
                campaign.observe(r, bad)

    def test_no_extra_budget(self):
        s = points(1, 2)
        s["probes"]["a"]["cost"] = 2
        with self.assertRaises(ValueError):
            observed(s, a="2")

    def test_reject_invalid_specs(self):
        bad = [
            {"probes": {}},
            {"axes": []},
            {"axes": ["x", "x"]},
            {"budget": True},
            {"clouds": {"a": []}},
            {"clouds": {"a": [["2", "0"]]}},
            {"clouds": {}},
            {"denominator": 0},
            {"junk": True},
            {"checks": {"a": []}},
            {"observed": {"a": 1.5}},
        ]
        for v in bad:
            with self.subTest(v=v), self.assertRaises(ValueError):
                campaign.study(points(0, 2) | v)
        for v in (
            {"cost": 0},
            {"cost": False},
            {"error": "0"},
            {"error": "-1"},
            {"weights": {}},
            {"weights": {"absent": "1"}},
            {"drift": {"bad-name": "1"}},
        ):
            s = points(0, 1)
            s["probes"]["a"].update(v)
            with self.assertRaises(ValueError):
                campaign.study(s)


class LatentExperiments(unittest.TestCase):
    def test_chart_with_two_holes(self):
        s = masked()
        self.assertEqual(observed(s, b="2.1", c="4.1")["status"], "identified")
        self.assertEqual(observed(s, b="2.1", c="4.10001")["status"], "rejected")

    def test_scaled_parallel_direction(self):
        s = masked()
        s["latent"]["frames"] = {"other": [["-2", "0"], ["0", "1"]]}
        s["latent"]["rows"]["c"][0] = "other"
        self.assertEqual(observed(s, c="-2")["active"], [0])
        self.assertEqual(observed(s, c="4")["active"], [])

    def test_blind_requires_common_completion(self):
        s = masked()
        s["latent"]["rows"] = {
            k: ["identity", [v, "0"]] for k, v in zip("abc", ("1", "?", "?"), strict=True)
        }
        s["probes"]["c"]["weights"] = {"b": "1"}
        self.assertEqual(observed(s, b="100", c="100")["active"], [0])
        self.assertEqual(observed(s, b="100", c="-100")["active"], [])

    def test_incompatible_masks(self):
        for a, b in ((["1", "?"], ["?", "4"]), (["?", "?"], ["3", "4"]), (["1", "2"], ["3", "4"])):
            s = masked()
            s["latent"]["rows"]["b"][1] = a
            s["latent"]["rows"]["c"][1] = b
            with self.assertRaises(ValueError):
                campaign.study(s)

    def test_crosscheck_keeps_shared_value(self):
        s = masked()
        s["latent"]["rows"]["a"][1] = [["2", "1"], ["2", "1"]]
        s["checks"] = {"a": [[["1", "-1"], "0"]]}
        r = observed(s, b="2", c="4")
        self.assertEqual(len(r["checks"]["a"]["vertices"]), 2)
        self.assertEqual(observed(s, b="3")["active"], [])
        v = r["models"][0]["regions"]
        sample = next(i["model"] for i in v if "model" in i)
        a, b = sample["rows"]["a"]["readings"]
        self.assertEqual(a, b)
        self.assertTrue(1 <= Q(a) <= 3)

    def test_contradiction_before_inference(self):
        s = masked()
        s["checks"] = {"a": [[["1", "1"], "0"]]}
        r = campaign.study(s)
        self.assertEqual(r["status"], "inconsistent")
        self.assertTrue(r["checks"]["a"]["conflict"])

    def test_control_must_not_leak(self):
        for v in (
            {"b": [[["1", "0"], "2"]]},
            {"missing": [[["1", "1"], "2"]]},
            {"a": [[["0", "0"], "2"]]},
            {"a": [[["1"], "2"]]},
        ):
            with self.assertRaises(ValueError):
                campaign.study(masked() | {"checks": v})

    def test_generated_forecast(self):
        raw = synthetic()[0]
        s = inputs()["control"] | {"latent": raw}
        before = latent.study(raw)
        r = campaign.study(s)
        self.assertEqual([r["models"][i]["effects"] for i in r["active"]], before["minimal"])
        self.assertEqual(r["plan"]["selected"], ["fine"])
        for x in ("21", "27", "33", "63", "66"):
            got = observed(s, fine=x)
            expected = latent.observe(before, {"reading": [x, "1/100"]})
            self.assertEqual(
                got["active"],
                [i for i, v in enumerate(expected["trials"]) if v["status"] == "possible"],
            )

    def test_holes_cannot_be_injected_by_export(self):
        raw = synthetic()[0]
        parent = latent.study(raw)
        step = {
            "name": "design",
            "export": "base",
            "via": "campaign",
            "data": inputs()["control"] | {"latent": raw},
        }
        with self.assertRaises(ValueError):
            workflow.submit(step, {"base": parent})


class ScientificControls(unittest.TestCase):
    def test_window_and_counterexample(self):
        controls = saved("controls")
        self.assertEqual(controls["closure_minimum"], "55/47")
        self.assertGreater(Q(controls["with_closure"]["1.2715"]), 1)
        self.assertLess(Q(controls["with_closure"]["1.2716"]), 1)
        common = controls["common_readouts"][-1]
        r = observed(ytterbium("1.28"), **common)
        self.assertEqual(r["active"], [1, 2])
        self.assertEqual(r["status"], "exhausted")

    def test_exact_distances(self):
        r = saved("joint")
        self.assertEqual([p["scales"] for p in r["plans"][:2]], [["0"], ["0"]])
        self.assertTrue(7 < Q(r["plan"]["critical"]) < Q("7.02"))
        self.assertEqual(r["simplified"][0]["weights"], {"nm431": "1", "nm467": "-6/11"})
        self.assertEqual(r["simplified"][0]["error"], "1679/110")
        self.assertGreater(Q(r["simplified"][0]["margin"]), 7)
        self.assertEqual(check_polygons(r), saved("controls")["polygon"])

    def test_joint_input_excludes_opening(self):
        r = saved("joint")
        opened = readings()
        for k, v in opened["readings"].items():
            self.assertEqual(r["input"]["latent"]["rows"][k][1][0], "?")
            self.assertNotIn(v, json.dumps(r["input"]))
        self.assertEqual(campaign.observe(r, opened)["status"], "rejected")

    def test_hull_and_normal_geometry(self):
        p = parse(ytterbium())
        _, trials = compile_models(p)
        for model in trials[1:]:
            data = next(x["model"] for x in model["regions"] if "model" in x)
            _, v, w, _ = map(Q, data["rows"]["nm436"]["readings"])
            self.assertLessEqual(abs(v + w - 3685601950), 396)
            self.assertNotEqual(sum(map(Q, data["normal"])), 0)

    def test_audit_and_cli(self):
        with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(io.StringIO()):
            path = Path(d) / "result.json"
            self.assertEqual(campaign.main([str(EX / "triangle.toml"), "--json", str(path)]), 0)
            self.assertEqual(campaign.main(["--audit", str(path)]), 0)
            self.assertTrue(commands.replay_one(path)["ok"])
            data = json.loads(path.read_text())
            data["plan"]["worst"] = 1
            path.write_text(json.dumps(data))
            self.assertFalse(commands.replay_one(path)["ok"])
            with self.assertRaises(ValueError):
                campaign_lean.certificate(data)

    def test_cli_resume(self):
        with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(io.StringIO()):
            path = Path(d) / "result.json"
            self.assertEqual(
                campaign.main(
                    [
                        "--resume",
                        str(DATA / "control.json"),
                        "--read",
                        str(EX / "coarse.toml"),
                        "--json",
                        str(path),
                    ]
                ),
                0,
            )
            self.assertEqual(campaign.replay(path), saved("coarse"))

    def test_workflow_restart(self):
        prior = workflow.run(FLOW, through="joint")
        self.assertNotIn("opened", prior["results"])
        self.assertEqual(
            workflow.run(FLOW, prior=prior),
            json.loads((ROOT / "reports/workflow/campaign.json").read_text()),
        )

    def test_lean_text(self):
        for name in LEAN:
            self.assertEqual(
                campaign_lean.certificate(saved(name)), (EX / (name + ".lean")).read_text()
            )
