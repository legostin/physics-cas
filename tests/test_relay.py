import io
import itertools
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
from random import Random

from physics_cas import commands, lab, mixing, relay, relay_lean, workflow
from physics_cas import relay_fit as fit
from physics_cas.holdout_rows import Reading
from physics_cas.holdout_wave import Band
from research.mixing_inputs import load as source_model
from research.relay_checks import KEYS, PROOFS, validate
from research.relay_figure import figure
from research.relay_inputs import FLOW, ROOT, ZIP, forecast, load, measurements, source

EX = ROOT / "examples/relay"
OUT = ROOT / "reports/relay"


def saved(k):
    return json.loads((OUT / f"{k}.json").read_text())


def toy():
    return relay.generate(mixing.study(source_model("toy")), load("links"))


class GainCurve(unittest.TestCase):
    def test_signed_band(self):
        x = Band(-2, 5)
        self.assertEqual(fit.scale(x, -3), Band(-15, 6))
        z = fit.Extrema(-2, 5, -1, 4)
        self.assertEqual(z.transform(-3), fit.Extrema(-15, 6, -12, 3))
        self.assertEqual(z.transform(-3).transform(Q(-1, 3)), z)

    def test_constant(self):
        rows = relay.readings({"i": [0, 0, 4, 2], "j": [0, 0, -4, 2]})
        ext = {k: fit.Extrema(1, 1, 1, 1) for k in rows}
        self.assertIsNone(fit.response_range(rows, ext, 2, 1, False)["maximum"])
        for s in (1, -1):
            self.assertTrue(fit.response_range(rows, ext, 1, s, False)["empty"])
            self.assertEqual(fit.curve(rows, ext, s, False), [(0, 2, 0, ["i", "j"])])
        self.assertFalse(
            fit.adverse(rows, {k: {"i": z.record(), "j": z.record()} for k, z in ext.items()}, Q(2))
        )

    def test_hull(self):
        rng = Random(123)
        for _ in range(50):
            rows = {}
            ext = {}
            for key in "abcdef":
                rows[key] = Reading.load(
                    [0, 1, rng.randint(-5, 6), rng.randint(1, 3), rng.randrange(2)]
                )
                lo, hi = sorted([Q(rng.randint(-6, 6)) for _ in range(2)])
                ext[key] = fit.Extrema(lo - 1, hi + 2, lo, hi)
            for sign in (-1, 1):
                for inner in (False, True):
                    z = fit.curve(rows, ext, sign, inner)
                    self.assertEqual(z[0][0], 0)
                    self.assertTrue(
                        all(
                            a[0] < b[0] and a[2] < b[2] and a[1] + b[0] * a[2] == b[1] + b[0] * b[2]
                            for a, b in itertools.pairwise(z)
                        )
                    )
                    inv = fit.response_range(rows, ext, 1, sign, inner)
                    for x in [Q(0), Q(1, 7), Q(2), Q(19), *[t[0] for t in z]]:
                        table = fit.faces(
                            rows, {k: v.transform(sign * x) for k, v in ext.items()}, False, inner
                        )
                        left = max(a - u for a, _, u in table.values())
                        right = min(b + u for _, b, u in table.values())
                        ok = (
                            not inv["empty"]
                            and Q(inv["minimum"]) <= x
                            and (inv["maximum"] is None or Q(inv["maximum"]) >= x)
                        )
                        self.assertEqual(left <= right, ok)
                        required = max(d + x * m for _, d, m, _ in z)
                        self.assertEqual(required, fit.minimum(table)[0])

    def test_reverse_negative(self):
        rows = relay.readings({"x": [1, 1, -3, 1], "y": [2, 2, 5, 1]})
        vals = {"x": 2, "y": -2}
        ext = {k: fit.Extrema(*[Q(v)] * 4) for k, v in vals.items()}
        self.assertTrue(fit.response_range(rows, ext, 1, 1, True)["empty"])
        z = fit.response_range(rows, ext, 1, -1, True)
        self.assertEqual((z["minimum"], z["maximum"]), ("3/2", "5/2"))
        self.assertEqual(z["best"], {"magnitude": "2", "required": "0"})

    def test_single_window_diagonal(self):
        rows = relay.readings({"a": [2, 3, 9, 1]})
        ext = {"a": fit.Extrema(1, 5, 1, 5)}
        self.assertEqual(fit.decision(rows, ext, [1])["required"], ["0", "0"])
        d = fit.decision(rows, ext, [1, 2], True)
        self.assertEqual(d["required"], ["2", "2"])
        self.assertEqual(d["gates"]["1"]["outer"]["active"], ["a", "a"])

    def test_rounding(self):
        rows = relay.readings({"a": [0, 0, -2, 1, 1], "b": [0, 0, 2, 1, 1]})
        z = {key: fit.Extrema(0, 0, 0, 0) for key in rows}
        self.assertEqual(fit.decision(rows, z, [1])["required"], ["1", "1"])

    def test_unresolved(self):
        rows = relay.readings({"a": [0, 0, -2, 1], "b": [0, 0, 2, 1]})
        z = {key: fit.Extrema(-1, 1, 0, 0) for key in rows}
        d = fit.decision(rows, z, [Q("1.5")])
        self.assertEqual(d["gates"]["3/2"]["status"], "unresolved")
        self.assertEqual(relay.joint(["possible", "unresolved"]), "unresolved")
        self.assertEqual(relay.joint(["possible", "unresolved", "refuted"]), "refuted")


class Transfer(unittest.TestCase):
    def test_strip_level_and_drift(self):
        t = toy()["input"]
        w = relay.parse(t)[3]["source"]
        self.assertEqual((w.offset, w.drift), (0, 0))
        other = deepcopy(t)
        other["models"]["source"].update(offset=-100, drift="9/11")
        data = load("good")
        self.assertEqual(relay.study(other | data)["channels"], relay.study(t | data)["channels"])

    def test_common_across_channels(self):
        t = toy()
        z = relay.observe(t, load("good"))
        self.assertEqual(z["joint"]["source"], {"first": "possible", "other": "refuted"})
        self.assertEqual(z["null"], "refuted")
        self.assertEqual(relay.observe(t, load("bad"))["status"], "refuted")
        z = t["input"]
        z["profiles"]["first"]["x"] = -3
        r = relay.study(z | load("good"))
        self.assertEqual(r["status"], "refuted")

    def test_unfitted_null_slope(self):
        t = toy()["input"]
        w = relay.parse(t)[3]["source"]
        rows = relay.readings({"a": [0, 0, 4, 1], "b": [2, 2, 0, 1], "c": [4, 4, -4, 1]})
        z = fit.analyze(fit.Signal(w, Q(0)), rows, [2], Q("0.01"))
        self.assertEqual(z["some"]["required"], ["4", "4"])
        self.assertEqual(z["affine"]["required"], ["0", "0"])
        self.assertEqual(z["affine"]["slope"], "-2")

    def test_blend_different_reference(self):
        w = relay.parse(toy()["input"])[3]["source"]
        v = replace(w, reference=Q(2))
        b = fit.Blend((w, v), (Q(2), Q(3)), Q(1), Q(5))
        band = b.point(Q(4))
        self.assertLessEqual(band.low, -5)
        self.assertGreaterEqual(band.high, -5)

    def test_schema(self):
        model = toy()["input"]
        for d in (
            {"primary": 0},
            {"models": {}},
            {"gates": [2, 1]},
            {"extra": True},
            {"tolerance": 0},
            {"profiles": {"a": {"x": 1}, "b": {"y": 1}}},
            {"observations": {}},
            {"gates": [1, 2, 2]},
            {"observations": {"x": {"a": [1, 2, 3, 4, 0, True]}, "y": {"b": [0, 0, 1, 1]}}},
        ):
            with self.assertRaises(ValueError):
                relay.study(model | d)

    def test_observation_contract(self):
        with self.assertRaises(ValueError):
            relay.observe(toy(), load("good") | {"primary": 3})
        with self.assertRaises(ValueError):
            relay.observe(relay.observe(toy(), load("good")), load("bad"))
        with self.assertRaises(ValueError):
            relay.generate(mixing.study(source_model("small")), load("links"))
        with self.assertRaises(ValueError):
            relay.generate(mixing.study(source_model("toy")), toy()["input"])


class Archive(unittest.TestCase):
    def test_source(self):
        self.assertEqual(forecast(), load("frozen"))
        table = measurements(source(), Q(1, 2))["observations"]
        self.assertEqual(table, load("standard")["observations"])
        self.assertEqual(len(table["E3_E2"]), 11)
        for i, n in [(1, 35), (2, 47)]:
            self.assertEqual(sum(k.startswith(f"CSF{i}") for k in table["E3_Cs"]), n)
        self.assertEqual(table["E3_Cs"]["CSF1_r000"], ["57856", "57857", "-72", "40587/50"])
        self.assertEqual(table["E3_E2"]["r004"][-1], "3976780000000000/186565880906193")
        self.assertEqual(table["E3_E2"]["r007"][:2], ["117729/2", "117731/2"])

    def test_untrusted_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "other.zip"
            p.write_bytes(ZIP.read_bytes() + b"x")
            with self.assertRaises(ValueError):
                source(p)
        raw = source()
        raw["E3_Cs"][0][-1] = "different"
        with self.assertRaises(ValueError):
            measurements(raw, 0)

    def test_workflow(self):
        flow = workflow.run(FLOW)
        self.assertEqual(lab.encode(flow), (ROOT / "reports/workflow/relay.json").read_text())
        for k in KEYS:
            self.assertEqual(flow["results"][k], saved(k))
        self.assertEqual(validate(flow["results"]), saved("controls"))
        self.assertEqual(figure(flow["results"]), (OUT / "ranges.svg").read_text())

    def test_certificates(self):
        for k in PROOFS:
            s = relay_lean.certificate(saved(k))
            self.assertEqual(s, (EX / f"{k}.lean").read_text())
            self.assertNotIn("sorry", s)

    def test_forgery(self):
        r = saved("good")
        m = r["channels"]["y"]["models"]["source"]
        m["inferred"]["negative"]["inner"]["segments"][0][1] = "7"
        with self.assertRaises(ValueError):
            relay.audit(r)
        with self.assertRaises(ValueError):
            relay_lean.certificate(r)

    def test_robust_bound(self):
        z = saved("controls")["after_opening"]["standard"]
        d = z["deletions"]
        self.assertGreater(Q(d["1"]["smallest"]), Q("0.416"))
        self.assertEqual(d["2"]["proved"], 54)
        b = d["2"]["unproved"][0]
        self.assertLess(Q(b["counterexample"]["every"][1]), Q(b["baseline"]))
        self.assertLess(Q(z["reversed"]["b"]["every"]["required"][1]), Q("1.104"))

    def test_cli(self):
        self.assertTrue(commands.replay_one(OUT / "good.json")["ok"])
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            p = Path(tmp) / "report.json"
            q = Path(tmp) / "document.lean"
            self.assertEqual(relay.main([str(EX / "frozen.toml"), "--json", str(p)]), 0)
            self.assertEqual(
                relay.main(
                    ["--resume", str(p), "--read", str(EX / "standard.toml"), "--emit", str(q)]
                ),
                0,
            )
            self.assertEqual(q.read_text(), (EX / "standard.lean").read_text())
            self.assertEqual(relay.main(["--audit", str(p)]), 0)
            self.assertEqual(relay.main(["--replay", str(p)]), 0)
