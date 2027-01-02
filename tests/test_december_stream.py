import hashlib
import io
import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path

from research.december import audit, source, stream, verify


def export():
    header = {"meta": {"lean": {"githash": source.LEAN}, "format": {"version": "3.1.0"}}}
    rows = [
        header,
        {"in": 7, "str": {"pre": 1, "str": "Foo"}},
        {"in": 8, "str": {"pre": 0, "str": "Foo"}},
        {"in": 9, "str": {"pre": 8, "str": "bar"}},
        {"thm": {"name": 9, "value": 5}},
    ]
    return b"".join(json.dumps(row, separators=(",", ":")).encode() + b"\n" for row in rows)


class StreamEvidence(unittest.TestCase):
    def test_forward(self):
        raw = export()
        sink = io.BytesIO()
        f = stream.Forward(io.BytesIO(raw), sink, "Foo.bar")
        observed = verify.describe_stream(f)
        f.target.finish()
        self.assertEqual(sink.getvalue(), raw)
        self.assertEqual(observed["sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(observed["lines"], 5)
        for block in (1, 2, 11, 101, 2**20):
            match = stream.Target("Foo.bar")
            for i in range(0, len(raw), block):
                match.feed(raw[i : i + block])
            match.finish()

    def test_wrong_target(self):
        raw = export()
        for data in (
            raw[:-1],
            raw + b"{}\n",
            raw.replace(b'"pre":8', b'"pre":7'),
            raw.replace(b'"name":9', b'"name":8'),
            raw.replace(b'"thm":', b'"def":'),
            raw.replace(b'"in":9', b'"in":true'),
            raw.replace(b'"value":5', b'"type":5'),
        ):
            with self.assertRaises(ValueError):
                match = stream.Target("Foo.bar")
                match.feed(data)
                match.finish()

    def test_short_write(self):
        class Partial:
            @staticmethod
            def write(b):
                return len(b) - 1

        f = stream.Forward(io.BytesIO(export()), Partial(), "Foo.bar")
        with self.assertRaisesRegex(ValueError, "Short write"):
            f.read(10)

    @unittest.skipUnless(os.name == "posix", "shell fixture")
    def test_subprocess(self):
        # Check transport and error propagation with stub processes only.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, checker = root / "emit", root / "consume"
            (root / "input").write_bytes(export())
            for f, body in ((src, "cat input"), (checker, "cat >received")):
                f.write_text("#!/bin/sh\n" + body + "\n")
                f.chmod(0o700)

            def run():
                return stream.stream(root, os.environ, src, "M", "Foo.bar", checker, 1)

            self.assertEqual(run()["bytes"], len(export()))
            self.assertEqual((root / "received").read_bytes(), export())
            config = json.loads((root / "stdin.json").read_text())
            self.assertTrue(config["use_stdin"] and config["unpermitted_axiom_hard_error"])
            self.assertEqual(config["permitted_axioms"], source.AXIOMS)
            for err in ("echo rejected >&2; exit 1", "echo warning"):
                checker.write_text("#!/bin/sh\ncat >/dev/null\n" + err + "\n")
                with self.assertRaises(ValueError):
                    run()
            checker.write_text("#!/bin/sh\ncat >/dev/null\n")
            src.write_text("#!/bin/sh\ncat input\nexit 2\n")
            with self.assertRaisesRegex(ValueError, "lean4export"):
                run()
            checker.write_text("#!/bin/sh\nexit 1\n")
            src.write_text("#!/bin/sh\ncat input\nhead -c 2000000 /dev/zero\n")
            with self.assertRaisesRegex(ValueError, "early"):
                run()

    def test_overlays(self):
        fields = stream.audit_fields()
        for key in [*audit.records(), "fields"]:
            case, module, name, files = stream.solution(key)
            if key == "fields":
                self.assertEqual(fields["theorem"], name)
                self.assertEqual(
                    fields["source_tree"], audit.verify(record="cosmic")["cosmic"]["sources_sha256"]
                )
                self.assertEqual(len(files), 32)
                self.assertIs(case, source.CASES["cosmic"])
            else:
                self.assertEqual(audit.verify(record=key)[key]["theorem"], name)
            if files:
                self.assertEqual(list(files)[-1], module)
        with self.assertRaises(ValueError):
            stream.solution("../fields")

    def test_archived(self):
        original = stream.audit_fields()
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "records"
            shutil.copytree(audit.OUT, dest)
            for key in (
                "source_revision",
                "lean4export",
                "source_tree",
                "theorem",
                "verified",
                "checker",
                "axioms",
                "scope",
                "modules",
                "stream",
                "extra",
            ):
                with self.subTest(field=key), self.assertRaises(ValueError):
                    (dest / "stream-fields.json").write_text(json.dumps(original | {key: None}))
                    stream.audit_fields(dest)
