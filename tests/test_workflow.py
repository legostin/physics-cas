"""Typed transfers, lazy test data and self-contained scenario replay."""

import json
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from physics_cas import commands, lab, workflow

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
SCENARIOS = EX / "workflow"


def example(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def source():
    return {"name": "test", "run": "lab", "data": example("waves/mode")}


class Workflow(unittest.TestCase):
    def test_independent_runs_match_archives(self):
        for case, exp in (
            ("fields", "waves"),
            ("mediators", "drive"),
            ("oscillations", "feedback"),
        ):
            r = workflow.run(SCENARIOS / (case + ".toml"))
            self.assertEqual(
                lab.encode(r), (ROOT / "reports/workflow" / (case + ".json")).read_text()
            )
            for name, row in r["results"].items():
                file = "mode" if name == "invariants" else "exact" if name == "matrix" else name
                self.assertEqual(
                    lab.encode(row), (ROOT / "reports" / exp / (file + ".json")).read_text()
                )

    def test_no_future_read_and_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "run.toml"
            p.write_text(
                (SCENARIOS / "fields.toml")
                .read_text()
                .replace("../waves/hidden.toml", "missing.toml")
                .replace("../waves/", str(EX / "waves") + "/")
            )
            prior = workflow.run(p, through="invariants")
            self.assertNotIn("checked", prior["results"])
            self.assertNotIn("observed", prior["results"]["fit"]["input"])
            completed = workflow.run(SCENARIOS / "fields.toml", prior=prior)
            self.assertEqual(
                completed["results"]["checked"]["validation"]["mode"]["status"], "witness"
            )
            prior["results"]["fit"]["family"]["rank"] = 7
            with self.assertRaisesRegex(ValueError, "сохранённая часть"):
                workflow.run(p, prior=prior)

    def test_refuse_changed_input_and_checks(self):
        s = source()
        prior = workflow.study([s])
        for change in ({"expect": {"status": "SYMBOLIC"}}, {"data": s["data"] | {"degree": 1}}):
            with self.assertRaisesRegex(ValueError, "сохранённая часть"):
                workflow.study([s | change], prior)
        with self.assertRaises(ValueError):
            workflow.study([s], workflow.study([s, s | {"name": "again"}]))

    def test_assertions(self):
        s = source()
        workflow.study([s | {"expect": {"search.independent.0": 1}}])
        for key, value in (
            ("search.independent.1", 0),
            ("search.independent.0", True),
            ("status", "ABSENT"),
            ("search.independent.5", 2),
            ("search.missing", None),
        ):
            with self.assertRaisesRegex(ValueError, "Шаг test"):
                workflow.study([s | {"expect": {key: value}}])

    def test_disallow_recursive_imports_and_paths(self):
        for name in ("workflow", "replay", "os", "../lab"):
            with (
                patch("physics_cas.commands.import_module", side_effect=AssertionError),
                self.assertRaises(ValueError),
            ):
                workflow.study([source() | {"run": name}])
        with self.assertRaises(ValueError):
            workflow.study([source() | {"file": "input.toml"}])

    def test_invalid_graph(self):
        s = source()
        for steps in (
            [],
            [s, s],
            [s | {"observe": "next"}],
            [s | {"name": "_bad"}],
            [{"name": "loop", "export": "loop"}],
            [s, {"name": "c", "export": "test"}],
        ):
            with self.assertRaises(ValueError):
                workflow.study(steps)

    def test_scaling_and_bridge(self):
        r = workflow.study(
            [
                {"name": "fit", "run": "scaling", "data": example("scaling/orbits")},
                {"name": "tangent", "export": "fit", "index": 79, "axis": "radius"},
                {"name": "laws", "run": "bridge", "data": example("bridge/binary")},
                {
                    "name": "lifted",
                    "export": "laws",
                    "index": 0,
                    "domains": ["gravity", "electric"],
                    "circular": False,
                },
            ]
        )
        for name in ("tangent", "lifted"):
            self.assertEqual(r["results"][name]["format"], lab.FORMAT)
            self.assertEqual(r["results"][name]["status"], "SYMBOLIC")

    def test_enclose_branches(self):
        r = workflow.study(
            [
                {"name": "noisy", "run": "enclose", "data": example("enclose/noisy")},
                {"name": "see", "observe": "noisy", "data": example("enclose/readings")},
                {"name": "trial", "export": "noisy", "data": example("drive/options")},
            ]
        )
        self.assertIn("test", r["results"]["see"])
        self.assertNotIn("test", r["results"]["noisy"])
        self.assertEqual(r["results"]["trial"]["format"], "physics-cas/drive/1")

    def test_self_contained_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "copy.json"
            r = workflow.study([source()])
            path.write_text(lab.encode(r))
            with patch("physics_cas.workflow.tomllib.loads", side_effect=AssertionError):
                self.assertTrue(commands.replay_one(path)["ok"])
            r["results"]["test"]["status"] = "UNRESOLVED"
            path.write_text(lab.encode(r))
            self.assertFalse(commands.replay_one(path)["ok"])

    def test_cli(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            redirect_stdout(StringIO()),
            redirect_stderr(StringIO()),
        ):
            path = Path(tmp) / "study.json"
            final = Path(tmp) / "final.json"
            flow = Path(tmp) / "flow.json"
            args = [str(SCENARIOS / "oscillations.toml")]
            self.assertEqual(workflow.main(args + ["--through", "matrix", "--json", str(path)]), 0)
            self.assertEqual(workflow.main(args + ["--resume", str(path), "--json", str(final)]), 0)
            self.assertEqual(
                workflow.main(["--replay", str(final), "--extract", "free", "--json", str(flow)]), 0
            )
            self.assertTrue(commands.replay_one(flow)["ok"])
            self.assertNotIn("free", json.loads(path.read_text())["results"])
            self.assertEqual(workflow.main(args + ["--through", "missing"]), 1)
            with self.assertRaises(SystemExit):
                workflow.main(["--replay", str(final), "--extract", "free", "--json", str(final)])
