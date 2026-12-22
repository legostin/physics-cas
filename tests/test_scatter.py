"""Boundary conditions, continuous ambiguity, direct radial inversion and controls."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from physics_cas import commands, field, lab, scatter, workflow
from physics_cas.enclose_family import Band
from physics_cas.interval_design import fit
from physics_cas.scatter_flux import CHANNELS, balance, envelope, surface
from physics_cas.scatter_inverse import impedance, peel, stable, stack, strings
from physics_cas.scatter_lean import certificate
from research.scatter_inputs import ROOT, TRUE, cases, physical, radial, raw


def study_input(z):
    media = tuple(map(Q, z))
    n = len(media) - 2
    angles = [Q(2 * i, max(n, 1)) - 1 for i in range(n + 1)]
    return {"order": n, "left": str(media[0]), "samples": raw(media, angles)}


class Layers(unittest.TestCase):
    def test_round_trip(self):
        for r in (
            (Q(0),),
            (Q(1, 3), Q(-1, 3)),
            (Q(-1, 2), Q(0), Q(1, 5)),
            (Q(1, 3), Q(2, 3), Q(0), Q(-3, 4)),
        ):
            a, b = stack(r)
            self.assertTrue(stable(b))
            self.assertEqual(peel(a, b), r)
            self.assertEqual(stack(tuple(-v for v in r)), (tuple(-v for v in a), b))
            self.assertEqual(stack(r[::-1]), (a[::-1], b))
        self.assertIsNone(peel((Q(1),), (Q(1),)))
        self.assertFalse(stable((Q(1), Q(2))))
        self.assertFalse(stable((Q(1), Q(1))))

    def test_all_flux_channels_independently(self):
        r = tuple(map(Q, ["-1/2", "-1/3", "1/2", "-2/15"]))
        self.assertEqual(impedance(Q(1), r), TRUE)
        for x in (Q(-1), Q(-2, 5), Q(0), Q(1, 3), Q(1)):
            for s in (Q(1, 7), Q(1, 2), Q(1)):
                left, t, real = physical(TRUE, x, s)
                right, t2, _ = physical(TRUE[::-1], x, s)
                self.assertEqual(t, t2)
                values = (left, right, t, 1 - left - t, real)
                for channel, value in zip(CHANNELS, values, strict=True):
                    self.assertEqual(surface(r, channel, x).value((s,)), value)
                row = balance(r, x, s)
                self.assertEqual(sum(map(Q, row["absorbed"])), 1 - left - t)
                self.assertTrue(all(Q(v) >= 0 for v in row["absorbed"]))

    def test_enclosure(self):
        r = tuple(map(Q, ["-1/2", "-1/3", "1/2", "-2/15"]))
        for mode in CHANNELS:
            span = Band(Q(1, 3), Q(2, 3))
            f = envelope(r, (mode, Q(2, 3), span, Q(1, 100), 1))
            for k in range(31):
                self.assertTrue(
                    Band.parse(f["range"]).contains(
                        surface(r, mode, Q(2, 3)).value((Q(k + 30, 90),))
                    )
                )

    def test_partial_identifiability(self):
        r = scatter.study(study_input([1, 3, 4, 2, 7]))
        self.assertEqual(r["inverse"]["status"], "rational_only")
        self.assertIn(["1", "3", "4", "2", "7"], [v["impedances"] for v in r["models"].values()])

    def test_constant_and_irrational_cases(self):
        for z, n in (([1, 1], 1), ([1, 3], 2)):
            r = scatter.study(study_input(z))
            self.assertEqual(len(r["models"]), n)
            self.assertEqual(r["inverse"]["order"], 0)
        unknown = scatter.study({"left": "1", "order": 0, "samples": [["1", "1", "1/3"]]})
        self.assertEqual(unknown["inverse"]["status"], "unresolved")
        with self.assertRaises(ValueError):
            certificate(unknown)

    def test_matched_interior(self):
        r = scatter.study(study_input([1, 2, 2, 1]))
        self.assertEqual(len(r["models"]), 2)
        self.assertEqual(r["models"]["m00"]["interfaces"][1], "0")

    def test_extra_node(self):
        s = study_input([1, 2, 3])
        s["samples"].append(["0", "1", "1/5"])
        self.assertEqual(scatter.study(s)["inverse"]["reason"], "interpolation")
        s = study_input([1, 2, 3]) | {"right": "2"}
        self.assertEqual(scatter.study(s)["inverse"]["reason"], "endpoint")

    def test_infer_order(self):
        s = study_input([1, 2, 3])
        s["order"] = 4
        s["samples"] += raw(tuple(map(Q, [1, 2, 3])), [Q(-1, 2), Q(0), Q(1, 2)])
        r = scatter.study(s)
        self.assertEqual(r["inverse"]["order"], 1)

    def test_global_scale(self):
        s = study_input([1, 2, 3, 4])
        a, b = scatter.study(s), scatter.study(s | {"left": "7/2"})
        for key, row in a["models"].items():
            self.assertEqual(row["interfaces"], b["models"][key]["interfaces"])
            self.assertEqual(
                strings([Q(v) * Q(7, 2) for v in row["impedances"]]), b["models"][key]["impedances"]
            )

    def test_input_guards(self):
        s = study_input([1, 2, 3])
        for bad in (
            {"order": True},
            {"order": 2},
            {"order": 8},
            {"left": "-2"},
            {"right": "0"},
            {"samples": [["0", "1", "1"]]},
            {"samples": [["0", "1", "0"]] * 2},
            {"samples": [["1.1", "1", "0"]]},
            {"samples": [["0", 1, "0"]]},
            {"stress": "1/100"},
            {"unknown": "1"},
        ):
            with self.assertRaises(ValueError):
                scatter.study(s | bad)
        for row in (
            ["left", "0", "0", "1", "0", 1],
            ["left", "0", "1/2", "1/4", "0", 1],
            ["through", "0", "1", "1", "0", False],
            ["bad", "0", "1", "1", "0", 1],
        ):
            with self.assertRaises(ValueError):
                scatter.study(s | {"points": {"bad": row}})


class Radial(unittest.TestCase):
    def test_direct_reconstruction_never_factors(self):
        with patch("physics_cas.scatter_inverse.factors", side_effect=AssertionError):
            r = scatter.study(radial(TRUE))
        self.assertEqual(r["inverse"]["status"], "real_complete")
        self.assertEqual(r["models"]["m00"]["impedances"], strings(TRUE))

    def test_varied_profiles(self):
        for n in range(1, 10):
            r = tuple(Q((-1) ** (i + n), i + 3) for i in range(n + 1))
            z = impedance(Q(1), r)
            result = scatter.study(radial(z))
            self.assertIn(strings(r), [v["interfaces"] for v in result["models"].values()])

    def test_fixed_sign_and_missing_endpoint(self):
        s = radial(TRUE)
        s.pop("right")
        s["samples"] += raw(TRUE, [Q(1)])
        r = scatter.study(s)
        self.assertEqual(r["duals"], {"m00": "m01", "m01": "m00"})

    def test_missing_or_bad_sweep(self):
        s = radial(TRUE)
        for value in ("0", "1", "2", "-1/3"):
            with self.assertRaises(ValueError):
                scatter.study(s | {"sweep": s["sweep"] | {"radius": value}})
        s["sweep"]["samples"].pop()
        with self.assertRaises(ValueError):
            scatter.study(s)

    def test_extra_sweep_point(self):
        s = radial(TRUE)
        s["sweep"]["samples"] += [["1", "1", "0", "1/2"]]
        self.assertEqual(scatter.study(s)["inverse"]["status"], "inconsistent")
        s["sweep"]["samples"][-1][2] = "3/4"
        with self.assertRaises(ValueError):
            scatter.study(s)

    def test_global_sign_remains(self):
        s = cases()[0]["pair"]
        r = scatter.study(s)
        self.assertEqual(r["plan"]["selected"], ["phase"])
        self.assertEqual(r["plan"]["margin"], "79/50")
        self.assertEqual(r["reductions"]["Ay"]["weight"], "d/c")
        self.assertEqual(r["reductions"]["Az"]["weight"], "c/d")
        self.assertEqual(scatter.study(s | {"budget": 1})["plan"]["separated"], 0)

    def test_sensitivity_has_distinct_roles(self):
        result = scatter.study(cases()[0]["contrast"])
        row = result["stress"]["m00"]
        self.assertEqual(row["status"], "overlap_everywhere")
        self.assertTrue(row["distinct"])
        self.assertEqual(row["experiment"]["selected"], ["test2_2"])
        self.assertEqual(result["plan"]["selected"], [])
        self.assertGreater(Q(row["experiment"]["margin"]), Q(1, 3))
        for v in row["difference"]:
            self.assertLess(abs(Q(v)), Q(1, 100))

    def test_long_precision(self):
        spec = cases()[0]["long"]
        self.assertEqual(scatter.study(spec)["inverse"]["order"], 16)
        self.assertEqual(scatter.study(cases()[0]["wrong"])["inverse"]["status"], "inconsistent")


class Protocol(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.studies, cls.parts = cases()
        cls.plan = scatter.study(cls.studies["plan"])

    def test_complete_ambiguity_and_choice(self):
        self.assertEqual(self.plan["inverse"]["status"], "real_complete")
        self.assertEqual(len(self.plan["models"]), 8)
        self.assertEqual(self.plan["plan"]["selected"], ["pad4"])
        self.assertEqual(self.plan["plan"]["separated"], 28)
        self.assertGreater(Q(self.plan["plan"]["margin"]), Q(7, 1000))
        for t in self.plan["plan"]["trials"]:
            if t["points"] and not t["points"][0].startswith("pad"):
                self.assertEqual(t["separated"], 0)

    def test_unresolved_is_separate(self):
        table = {"t": {"inner": ["0", "1"], "outer": ["-1", "2"]}}
        self.assertEqual(fit(table, {"t": Q(-1)}), "unresolved")
        self.assertEqual(fit(table, {"t": Q(1)}), "compatible")
        self.assertEqual(fit(table, {"t": Q(3)}), "excluded")

    def test_error_and_budget(self):
        self.assertEqual(scatter.study(self.studies["noisy"])["plan"]["separated"], 21)
        self.assertFalse(scatter.study(self.studies["plan"] | {"budget": 0})["plan"]["selected"])
        with self.assertRaises(ValueError):
            scatter.study(self.studies["plan"] | {"budget": 2})

    def test_preconditioning(self):
        s = self.studies["plan"] | {"data": self.parts["read"]["opened"]}
        r = scatter.study(s)
        self.assertEqual(r["plan"]["active"], ["m01"])
        self.assertFalse(r["plan"]["selected"])

    def test_no_control_leak(self):
        for key, target in (("read", "m01"), ("second", "m05")):
            r = scatter.observe(self.plan, self.parts[key])
            self.assertEqual(r["plan"], self.plan["plan"])
            self.assertEqual(r["survivors"], [target])
            with self.assertRaises(ValueError):
                scatter.observe(r, self.parts[key])
        for bad in ({"opened": {}}, {"opened": {"pad1": "0"}}, {"data": {"pad4": "0"}}):
            with self.assertRaises(ValueError):
                scatter.observe(self.plan, bad)

    def test_field_export(self):
        r = scatter.observe(self.plan, self.parts["read"])
        for name in ("direct", "dual"):
            u = scatter.export(r, self.parts[name])
            w = field.experiment(u).report
            self.assertEqual(w["status"], "SYMBOLIC")
            self.assertIn("4*u_x", str(w["search"]["basis"]))
        for bad in ({"speed": "0"}, {"channel": "g"}, {"region": -1}, {"profile": "m03"}):
            with self.assertRaises(ValueError):
                scatter.export(r, self.parts["direct"] | bad)

    def test_embedded_workflow(self):
        path = ROOT / "workflow/scatter.toml"
        start = workflow.run(path, through="plan")
        self.assertEqual(start["results"]["plan"], self.plan)
        full = workflow.run(path, prior=start)
        self.assertEqual(workflow.replay(ROOT.parent / "reports/workflow/scatter.json"), full)
        for name in ("direct", "dual"):
            row = full["results"][name]
            self.assertEqual(
                workflow.study([{"name": "a", "run": "field", "data": row["input"]}])["results"][
                    "a"
                ],
                row,
            )

    def test_cli_and_audit(self):
        with (
            tempfile.TemporaryDirectory() as d,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            path = Path(d) / "plan.json"
            src = ROOT / "scatter"
            self.assertEqual(scatter.main([str(src / "plan.toml"), "--json", str(path)]), 0)
            self.assertEqual(path.read_text(), lab.encode(self.plan))
            self.assertTrue(commands.replay_one(path)["ok"])
            self.assertEqual(scatter.main(["--audit", str(path)]), 0)
            out = Path(d) / "open.json"
            self.assertEqual(
                scatter.main(
                    ["--resume", str(path), "--read", str(src / "read.toml"), "--json", str(out)]
                ),
                0,
            )
            self.assertEqual(json.loads(out.read_text())["survivors"], ["m01"])
            bad = deepcopy(self.plan)
            bad["models"]["m01"]["interfaces"][0] = "0"
            path.write_text(lab.encode(bad))
            self.assertFalse(commands.replay_one(path)["ok"])
            self.assertEqual(scatter.main(["--audit", str(path)]), 1)
