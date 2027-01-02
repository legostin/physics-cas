import copy
import hashlib
import io
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from research.december import audit, derive, source, verify


class ExternalInputs(unittest.TestCase):
    def test_list(self):
        for key, count in (("focus", 651), ("ent", 1423), ("cosmic", 4295)):
            case = source.CASES[key]
            files = case.sources()
            self.assertEqual(len(set(files)), count)
            self.assertIn(case.config["solution_module"].replace(".", "/") + ".lean", files)
            self.assertTrue(all(f.startswith(case.library + "/") for f in files))
            self.assertFalse(set(files) & {case.task + ".lean"})
            self.assertEqual(case.config["permitted_axioms"], source.AXIOMS)
            with (
                patch.object(source.Path, "read_bytes", return_value=b"bad\n"),
                self.assertRaises(ValueError),
            ):
                case.sources()

    def test_overlapping_packages(self):
        a = source.CASES["focus"]
        b = source.CASES["cosmic"]
        root = Path("work")
        self.assertEqual(a.library, b.library)
        self.assertEqual(len(set(a.sources()) & set(b.sources())), 490)
        self.assertEqual(a.work(root), root)
        self.assertNotEqual(a.work(root), b.work(root))
        self.assertNotIn(b.folder, derive.APPLICATIONS)

    def test_local_corruption(self):
        with tempfile.TemporaryDirectory() as work:
            file = Path(work) / "lib/new.lean"
            with self.assertRaises(ValueError):
                source.put(file, b"test", False)
            source.put(file, b"test", True)
            source.put(file, b"test", False)
            for create in True, False:
                with self.assertRaises(ValueError):
                    source.put(file, b"other", create)
            self.assertEqual(file.read_bytes(), b"test")

    def test_changed_object(self):
        data = b"hello\n"
        oid = hashlib.sha1(b"blob 6\0" + data).hexdigest().encode()
        listing = b"100644 blob " + oid + b"\tlean/A.lean\0"
        info = oid + b" blob 6\n"

        def execute(raw):
            with patch.object(source, "git", side_effect=[listing, info, info + raw + b"\n"]):
                return dict(source.objects(Path("/unused"), {"A.lean"}, False))

        self.assertEqual(execute(data), {"A.lean": data})
        for body in (b"hullo\n", b"short", data + b"x"):
            with self.assertRaises(ValueError):
                execute(body)

    def test_corollaries(self):
        for key in derive.APPLICATIONS:
            case = source.CASES[key]
            conf, files = derive.material(case)
            self.assertEqual(
                files["challenge"].replace(
                    case.config["challenge_module"].encode(),
                    case.config["solution_module"].encode(),
                ),
                files["solution"],
            )
            for raw in files.values():
                self.assertIn(b"GrowingTests.select", raw)
                self.assertNotIn(b"sorry", raw)
            self.assertNotEqual(case.config["theorem_names"], conf["theorem_names"])
            self.assertEqual(conf["permitted_axioms"], source.AXIOMS)


class ReplayChecks(unittest.TestCase):
    def test_summary(self):
        log = "Parsed challenge.ndjson · 45 constants\nParsed solution.ndjson · 80 constants\n" + (
            "\n".join(verify.MARKERS)
        )
        self.assertEqual(verify.constants(log), {"challenge": 45, "solution": 80})
        for bad in (
            log.replace("45", "0"),
            log.replace("80", "-1"),
            log + log,
            log + "\nerror: fail",
            "\n".join(reversed(log.splitlines())),
            *(log.replace(k, "") for k in verify.MARKERS),
        ):
            with self.assertRaises(ValueError):
                verify.constants(bad)

    def test_use_only_named_axiom_dump(self):
        for case in source.CASES.values():
            name = case.config["theorem_names"][0]
            text = f"'{name}' depends on axioms: [Quot.sound,\n Classical.choice, propext]"
            self.assertEqual(verify.attest(text, case), sorted(source.AXIOMS))
            for bad in [
                text.replace(name, name + "x"),
                text.replace("propext", "sorryAx"),
                text.replace("propext", "propext, myExtra"),
                text + text,
            ]:
                with self.assertRaises(ValueError):
                    verify.attest(bad, case)

    def test_driver_failure_is_not_a_negative_control(self):
        for exit_code in (-9, 0):
            with (
                patch.object(
                    verify.subprocess,
                    "run",
                    return_value=subprocess.CompletedProcess(
                        ["lean"], exit_code, "irrelevant output"
                    ),
                ),
                self.assertRaises(RuntimeError),
            ):
                verify.checked(["lean"], Path("."), {}, reject=True)

    def test_export(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "input.ndjson"
            header = json.dumps(
                {"meta": {"lean": {"githash": source.LEAN}, "format": {"version": "3.1.0"}}}
            )
            data = (header + "\n" + "x" * (2**20) + "\n").encode()
            path.write_bytes(data)
            self.assertEqual(
                verify.describe(path),
                {"lines": 2, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()},
            )
            for bad in [
                data[:-1],
                data.replace(b"3.1.0", b"1.0.0"),
                data.replace(source.LEAN.encode(), b"other"),
            ]:
                path.write_bytes(bad)
                with self.assertRaises(ValueError):
                    verify.describe(path)

    def test_record_selection(self):
        self.assertEqual(len(audit.records()), 8)
        for name in audit.records():
            with self.subTest(record=name):
                self.assertEqual(list(audit.verify(record=name)), [name])
        with self.assertRaises(ValueError):
            audit.verify(record="../foo")
        self.assertEqual(source.CASES["cosmic"].work(Path("out")), Path("out/cosmos"))
        self.assertEqual(source.CASES["focus"].work(Path("out")), Path("out"))

    @staticmethod
    def sample():
        header = {"meta": {"lean": {"githash": source.LEAN}, "format": {"version": "3.1.0"}}}
        return (json.dumps(header) + "\n" + "a" * (2**20 + 1) + "\n").encode()

    def test_export_stream(self):
        data = self.sample()
        self.assertEqual(
            verify.describe_stream(io.BytesIO(data), len(data))["sha256"],
            hashlib.sha256(data).hexdigest(),
        )
        for raw in (b"", data[:-1], data[: data.index(b"\n") + 1], b"a" * (2**20) + data):
            with self.assertRaises(ValueError):
                verify.describe_stream(io.BytesIO(raw))
        with self.assertRaises(ValueError):
            verify.describe_stream(io.BytesIO(data), len(data) - 1)
        with self.assertRaisesRegex(ValueError, "header is larger"):
            verify.describe_stream(io.BytesIO(data), 8)

    @unittest.skipUnless(shutil.which("zstd"), "optional archive reader")
    def test_compressed(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            data = self.sample()
            row = {}
            for name in ("challenge", "solution"):
                raw = data + name.encode() + b"\n"
                row[name] = verify.describe_stream(io.BytesIO(raw)) | {"constants": 8}
                path = folder / (name + ".ndjson.zst")
                path.write_bytes(subprocess.check_output(["zstd", "-qc"], input=raw))
            audit.compressed(row, folder)
            changed = copy.deepcopy(row)
            changed["challenge"]["sha256"] = "0" * 64
            with self.assertRaises(ValueError):
                audit.compressed(changed, folder)
            changed = copy.deepcopy(row)
            changed["solution"]["bytes"] -= 1
            with self.assertRaises(ValueError):
                audit.compressed(changed, folder)
            path.write_bytes(path.read_bytes()[:-1])
            with self.assertRaises(ValueError):
                audit.compressed(row, folder)
            self.assertEqual(len(list(folder.iterdir())), 2)

    def test_record_integrity(self):
        audit.verify()
        row = audit.audit(source.CASES["focus"], audit.OUT)
        for key in (
            "negative_control_rejected",
            "verified",
            "driver_sha256",
            "theorem",
            "lake_build_and_fresh_export",
            "lean",
            "axioms",
            "module_count",
        ):
            with self.assertRaises(ValueError):
                audit.validate(source.CASES["focus"], row | {key: None})
        case = source.CASES["ent"]
        record = audit.audit(case, audit.OUT, derived=True)
        for key in (
            "application_sha256",
            "generic_lemma_sha256",
            "source_theorem",
            "problem_reaches_placeholder",
        ):
            with self.assertRaises(ValueError):
                audit.validate(case, record | {key: None}, derived=True)

    def test_control_semantics(self):
        row = json.loads((audit.OUT / "controls.json").read_text())
        for key in row["controls"]:
            changed = copy.deepcopy(row)
            target = changed["controls"][key]
            target["nanoda_accepted"] = not target["nanoda_accepted"]
            with self.assertRaises(ValueError):
                audit.controls(changed)
