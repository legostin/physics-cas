"""Public entry points and cross-study reproducibility."""

import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

from physics_cas import commands
from physics_cas.__main__ import main

REPORTS = Path(__file__).resolve().parents[1] / "reports"


class Commands(unittest.TestCase):
    def test_help_lists_all_commands_and_dispatches(self):
        def help_for(args):
            with redirect_stdout(StringIO()) as out, self.assertRaises(SystemExit) as ctx:
                main([*args, "--help"])
            self.assertEqual(ctx.exception.code, 0)
            return out.getvalue()

        help_text = help_for([])
        for name in [*commands.COMMANDS, "replay"]:
            with self.subTest(command=name):
                self.assertIn(f"  {name:12} ", help_text)
                self.assertIn(name, help_for([name]))

    def test_reports_use_registered_versions(self):
        for p in REPORTS.glob("*/*.json"):
            obj = json.loads(p.read_text())
            if isinstance(obj, dict) and "format" in obj:
                self.assertIn(obj["format"], commands.FORMATS, p)
        self.assertEqual(set(commands.COMMANDS), set(commands.FORMATS.values()))

    def test_mixed_batch(self):
        files = ["synth/free_fall.json", "drive/training.json", "passive/peak.json"]
        with redirect_stdout(StringIO()) as out:
            code = main(["replay", "--json", *[str(REPORTS / f) for f in files]])
        self.assertEqual(code, 0)
        rows = json.loads(out.getvalue())
        self.assertEqual([r["command"] for r in rows], ["synth", "drive", "passive"])
        self.assertTrue(all(r["ok"] for r in rows))

    def test_missing_summary_changed_and_valid(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = REPORTS / "drive/training.json"
            changed = json.loads(src.read_text())
            changed["visible"]["lower"] = "0"
            temp = Path(tmp) / "changed.json"
            temp.write_text(json.dumps(changed))
            files = [Path(tmp) / "missing", REPORTS / "drive/controls.json", temp, src]
            with redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()) as err:
                self.assertEqual(main(["replay", *map(str, files)]), 1)
            self.assertEqual(err.getvalue().count("FAILED"), 3)
            self.assertIn("REPRODUCED drive", out.getvalue())

    def test_unsupported_format_never_imported(self):
        with tempfile.TemporaryDirectory() as tmp:
            temp = Path(tmp) / "bad.json"
            for schema in ("physics-cas/drive/2", "physics-cas/unknown/1", None, []):
                temp.write_text(json.dumps({"format": schema}))
                with patch("physics_cas.commands.import_module", side_effect=AssertionError):
                    self.assertFalse(commands.replay_one(temp)["ok"])
