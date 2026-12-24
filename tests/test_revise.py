"""Graph restrictions, minimax search, optimal-face transfer and refitting."""

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import commands, revise, revise_lean, workflow
from physics_cas.revise_models import from_campaign, parse
from research.revise_checks import ROOT, controls
from research.revise_inputs import charged, inputs, options

EX = ROOT / "examples/revise"
DATA = ROOT / "reports/revise"
FLOW = ROOT / "examples/workflow/revise.toml"


def saved(name, folder=DATA):
    return json.loads((folder / (name + ".json")).read_text())


def tiny(value="3/2", noise="0"):
    return {
        "features": ["z"],
        "states": {"o": ["0"], "a": ["1"], "b": ["2"]},
        "degree": 2,
        "edges": {"first": ["o", "o"], "second": ["o", "o"], "third": ["o", "a"]},
        "table": {
            "axes": ["x", "y"],
            "rows": {
                "first": ["identity", ["1", "0"]],
                "second": ["identity", [["0", noise], "1"]],
                "third": ["identity", [value, "0"]],
            },
            "effects": {"base": {"first": "1", "second": "0", "third": "1"}},
        },
    }


def extra(x="1", values=None, end="o"):
    return {
        "forecast": {
            "name": "future",
            "edge": ["o", end],
            "row": ["identity", values or ["0", "?"]],
            "responses": {"base": x},
        }
    }


def fit(spec):
    return revise.study(spec)["results"]["base"]


class Learn(unittest.TestCase):
    def test_parallel_and_cycle(self):
        p = tiny()
        p["edges"].update(first=["o", "a"], second=["a", "b"], third=["o", "b"])
        d = parse(p)
        self.assertEqual(len(d.potential), 2)
        for v in d.potential:
            self.assertEqual(v[0] + v[1], v[2])
        p["states"]["b"] = ["1"]
        d = parse(p)
        self.assertEqual(len(d.potential), 1)
        self.assertEqual(d.potential[0][0], d.potential[0][2])

    def test_minimum_and_aliases(self):
        model = fit(tiny())
        self.assertEqual(model["layers"]["degree1"]["minimum"], "1/2")
        self.assertEqual(model["layers"]["degree0"]["status"], "excluded")
        self.assertEqual(model["potential"], "degree1")
        (fam,) = model["sparse"]["families"]
        self.assertEqual(fam["equations"], [["z"], ["z^2"]])
        self.assertEqual(fam["faces"][0]["aliases"], [["1/2"]])

    def test_empty_dictionary(self):
        spec = tiny("1")
        spec["states"]["a"] = ["0"]
        r = revise.study(spec)
        self.assertEqual(r["status"], "unchanged")
        self.assertEqual(r["results"]["base"]["sparse"]["terms"], 0)
        self.assertEqual(
            revise.observe(r, extra("1", ["?", "0"], "b"))["results"]["base"]["sparse"][
                "prediction"
            ],
            [["1", "1"]],
        )

    def test_rank_deficient(self):
        p = tiny()
        p["table"]["rows"]["second"][1] = ["0", "0"]
        r = revise.study(p)
        self.assertEqual(r["status"], "background")
        self.assertIn("theorem constraints", revise_lean.certificate(r))

    def test_unit_threshold(self):
        self.assertEqual(revise.study(tiny("2"))["status"], "excluded")
        self.assertEqual(fit(tiny("2"))["layers"]["degree1"]["status"], "no_subunit_fit")
        self.assertEqual(revise.study(tiny("1.9999"))["status"], "revised")

    def test_zero_anchor(self):
        p = tiny()
        p["table"]["effects"]["base"]["third"] = "0"
        self.assertEqual(revise.study(p)["status"], "excluded")

    def test_fixed_profile(self):
        layer = fit(tiny() | {"profile": ["-2", "1"]})["layers"]["degree1"]
        self.assertEqual(layer["sample"]["coupling"], "-1/2")
        self.assertEqual(layer["sample"]["factorization"]["profile"], ["1", "-1/2"])
        bad = fit(tiny() | {"profile": ["0", "1"]})
        self.assertIsNone(bad["layers"]["degree1"]["sample"]["coupling"])
        self.assertFalse(bad["profile_certified"])

    def test_cross_check_precedes_search(self):
        p = tiny()
        p["checks"] = {"third": [[["1", "0"], "4"]]}
        r = revise.study(p)
        self.assertEqual(r["status"], "inconsistent")
        self.assertNotIn("results", r)
        self.assertIn(" < 0", revise_lean.certificate(r))

    def test_frontier_filters(self):
        def trial(k, limit):
            return fit(tiny() | {"frontier": {"terms": k, "ceiling": limit}})["frontier"]

        self.assertEqual(trial(0, "0.8")["status"], "above_ceiling")
        self.assertEqual(trial(1, "0.499")["status"], "above_ceiling")
        self.assertEqual(trial(1, "0.5")["minimum"], "1/2")

    def test_refuse_bad_settings(self):
        for bad in (
            {"degree": True},
            {"degree": 6},
            {"edges": {}},
            {"profile": ["0", "0"]},
            {"states": {"a": ["1"]}},
            {"features": ["x", "x"]},
            {"reading": "1"},
            {"frontier": {"terms": 1, "ceiling": "1"}},
            extra(values=["0", "1"]),
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                parse(tiny() | bad)
        p = tiny()
        p["table"]["effects"]["base"]["third"] = ["1", "1/10"]
        with self.assertRaises(ValueError):
            parse(p)


class Forecast(unittest.TestCase):
    def test_disconnected_rays(self):
        r = revise.study(tiny(noise="1/2") | extra())
        self.assertEqual(r["results"]["base"]["sparse"]["prediction"], [[None, "-2"], ["2", None]])
        self.assertEqual(revise.observe(r, {"reading": "0"})["status"], "refuted")
        self.assertEqual(revise.observe(r, {"reading": ["0", "2"]})["status"], "retained")

    def test_blind_all_or_none(self):
        self.assertEqual(fit(tiny() | extra())["sparse"]["prediction"], [])
        self.assertEqual(fit(tiny() | extra("0"))["sparse"]["prediction"], [[None, None]])

    def test_aliases_split(self):
        old = revise.study(tiny())
        f = revise.observe(old, extra("1", ["?", "0"], "b"))
        s = f["results"]["base"]["sparse"]
        self.assertEqual(s["prediction"], [["2", "2"], ["3", "3"]])
        self.assertEqual(s["uniform"], [])
        self.assertEqual(s["invisible"], {"z": "-1/2", "z^2": "1/2"})
        self.assertEqual(revise.audit(f), f)
        self.assertEqual(len(old["results"]["base"]["sparse"]["families"]), 1)

    def test_intersect_partial_face(self):
        p = tiny(noise="1/2")
        p["table"]["rows"]["third"][1][1] = "1/2"
        # Minimum requires the endpoint of the normal interval.
        r = fit(p | extra("1", ["?", "1"], "a"))
        self.assertEqual(r["layers"]["degree1"]["minimum"], "1/4")
        self.assertEqual(r["sparse"]["uniform"], [["7/4", "7/4"]])

    def test_predict_then_refit(self):
        d = charged()
        r = revise.study(d["gravity"])
        a = revise.observe(r, d["probe"])
        t = revise.observe(a, d["answer"])
        self.assertEqual(t, revise.study(d["gravity"] | d["probe"] | d["answer"]))
        self.assertEqual(t["status"], "retained")
        self.assertEqual(t["uniform_status"], "refuted")
        model = revise.observe(t, {"refit": True})["results"]["additive"]
        self.assertEqual(model["layers"]["degree2"]["minimum"], "3/8")
        self.assertEqual(model["sparse"]["families"][0]["equations"], [["ell*k"]])

    def test_illegal_order(self):
        r = revise.study(tiny())
        for data in ({"reading": "0"}, {"refit": True}, extra() | {"reading": "2"}):
            with self.assertRaises(ValueError):
                revise.observe(r, data)
        f = revise.observe(r, extra())
        with self.assertRaises(ValueError):
            revise.observe(f, {"refit": True})

    def test_future_does_not_change_basis(self):
        p = tiny()
        p["features"] = ["z", "h"]
        for key, point in p["states"].items():
            point.append(str(int(key == "b")))
        r = revise.study(p)
        f = revise.observe(r, extra("1", ["?", "0"], "b"))
        self.assertGreater(len(f["library"]), len(r["library"]))
        self.assertEqual(revise.audit(f), f)
        self.assertEqual(f["results"]["base"]["sparse"]["invisible"], {"h": "1"})


class Study(unittest.TestCase):
    def test_export_requires_direct_complete_data(self):
        d = ROOT / "reports/campaign"
        opened = saved("opened", d)
        self.assertEqual(from_campaign(opened, options()), saved("learn")["input"])
        with self.assertRaises(ValueError):
            from_campaign(saved("joint", d), options())
        with self.assertRaises(ValueError):
            from_campaign(opened, options() | inputs()["predict"])
        opened["input"]["observed"].pop("nm431")
        with self.assertRaises(ValueError):
            from_campaign(opened, options())

    def test_preopening_and_crosscheck(self):
        self.assertNotIn(inputs()["test"]["reading"][0], json.dumps(saved("predict")["input"]))
        d = {k: saved(k) for k in ("learn", "predict", "tested", "six", "charged")}
        self.assertEqual(controls(d), saved("controls"))
        self.assertEqual(d["tested"]["tested"], ["TW"])

    def test_all_formulas_on_training_edges(self):
        for key in ("tested", "six"):
            r = saved(key)
            cols = {k["term"]: list(map(Q, k["column"])) for k in r["library"]}
            tw = r["results"]["TW"]
            basis = list(
                zip(*[map(Q, row) for row in tw["layers"]["degree2"]["basis"]], strict=True)
            )
            for family in tw["sparse"]["families"]:
                (rec,) = family["faces"]
                theta = list(map(Q, rec["parameters"][4:-1]))
                for combo, c in zip(
                    family["equations"], [rec["sample"], *rec["aliases"]], strict=True
                ):
                    for i, row in enumerate(basis):
                        expected = sum(a * b for a, b in zip(row, theta, strict=True))
                        actual = sum(cols[k][i] * Q(v) for k, v in zip(combo, c, strict=True))
                        self.assertEqual(actual, expected)

    def test_cli_replay_and_tamper(self):
        with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(io.StringIO()):
            p = Path(d) / "example.json"
            self.assertEqual(
                revise.main(
                    [
                        "--resume",
                        str(DATA / "gravity.json"),
                        "--read",
                        str(EX / "probe.toml"),
                        "--json",
                        str(p),
                    ]
                ),
                0,
            )
            self.assertEqual(revise.replay(p), saved("probe"))
            self.assertTrue(commands.replay_one(p)["ok"])
            r = json.loads(p.read_text())
            r["results"]["additive"]["sparse"]["prediction"] = []
            p.write_text(json.dumps(r))
            self.assertFalse(commands.replay_one(p)["ok"])
            with self.assertRaises(ValueError):
                revise_lean.certificate(r)

    def test_workflow_restart(self):
        prior = workflow.run(FLOW, through="probe")
        self.assertNotIn("charged", prior["results"])
        self.assertEqual(
            workflow.run(FLOW, through="charged", prior=prior)["results"]["charged"],
            saved("charged"),
        )

    def test_lean_text(self):
        self.assertEqual(
            revise_lean.certificate(saved("charged")), (EX / "charged.lean").read_text()
        )
