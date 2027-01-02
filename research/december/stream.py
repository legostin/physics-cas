"""Check a fresh solution with Nanoda while retaining only a digest.

This is an optional second kernel run on the specified theorem. Use verify,
derive or extend for the independent comparison with a challenge statement.
Only run trusted source trees. There is no Landrun isolation.
"""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from contextlib import suppress
from pathlib import Path
from types import SimpleNamespace

from .audit import OUT, digest, records
from .audit import verify as audit_suite
from .derive import LEMMA, material
from .extend import PROJECTS
from .source import AXIOMS, CASES, EXPORTER, HERE, LEAN, REVISION, prepare, require
from .verify import attest, checked, describe_stream, environment, kernel_version

FIELDS = "PhysicsCAS.December.collapseTests"
# Integrity of the archived observation, not a claim of canonical serialization.
OBSERVED = {
    "bytes": 5999718071,
    "lines": 106026645,
    "sha256": "6500370a7a82148219b2fb0ebb7fab28c4facf2f950fca0c33803d831f656b4e",
}
STAGES = ["LEAN_AXIOMS_ALLOWED", "TARGET_THEOREM_LAST", "NANODA_STDIN_ACCEPTED"]
SCOPE = "Single-target solution. No challenge comparison or Landrun. No retained raw export."
FIELD_MODULES = ("CopyBound", "CopySharp", "CopyTensor", "CopyRay", "CopySignal")


def solution(key):
    """The root, target, and locally compiled modules in dependency order."""
    if key == "fields":
        project = PROJECTS["curvature"]
        modules = project.sources()["solution"]
        for name in FIELD_MODULES:
            modules["PhysicsCAS/" + name] = (LEMMA.parent / (name + ".lean")).read_bytes()
        modules["CurvatureFields"] = (HERE / "CurvatureFields.lean").read_bytes()
        return project.case, "CurvatureFields", FIELDS, modules
    require(key in records(), "Unknown proof")
    if key.startswith("extension-"):
        project = PROJECTS[key.removeprefix("extension-")]
        case, cfg, modules = project.case, project.configuration(), project.sources()["solution"]
    elif key.startswith("application-"):
        case = CASES[key.removeprefix("application-")]
        cfg, data = material(case)
        modules = {
            "PhysicsCAS/GrowingTests": LEMMA.read_bytes(),
            cfg["solution_module"]: data["solution"],
        }
    else:
        case = CASES[key]
        cfg, modules = case.config, {}
    (name,) = cfg["theorem_names"]
    return case, cfg["solution_module"], name, modules


class Target:
    """Track the name chain of a single target in the pinned NDJSON encoding.

    lean4export emits the target theorem after its dependencies. Fail closed on
    a different final declaration, even when that export is otherwise valid.
    """

    def __init__(self, name):
        self.parts = name.split(".")
        self.prefix = 0
        self.tail = b""
        self.last = b""

    def feed(self, chunk):
        buf = self.tail + chunk
        end = buf.rfind(b"\n") + 1
        self.tail = buf[end:]
        require(len(self.tail) <= 16 * 2**20, "Oversized export line")
        if not end:
            return
        self.last = buf[buf.rfind(b"\n", 0, end - 1) + 1 : end - 1]
        offset = 0
        while self.parts:
            token = b'"str":"' + self.parts[0].encode("ascii") + b'"'
            k = buf.find(token, offset, end)
            if k < 0:
                break
            start = buf.rfind(b"\n", 0, k) + 1
            offset = buf.index(b"\n", k) + 1
            item = json.loads(buf[start:offset])
            if item.get("str") == {"pre": self.prefix, "str": self.parts[0]}:
                idx = item.get("in")
                require(type(idx) is int and idx > 0, "Invalid name index")
                self.prefix = idx
                self.parts.pop(0)

    def finish(self):
        require(self.last and not self.parts and not self.tail, "Incomplete target name or export")
        last = json.loads(self.last)
        final = last.get("thm") if type(last) is dict else None
        require(
            type(final) is dict
            and type(final.get("name")) is int
            and final["name"] == self.prefix
            and "value" in final,
            "Wrong terminal theorem",
        )


class Forward:
    def __init__(self, source, sink, name):
        self.source, self.sink = source, sink
        self.target = Target(name)

    def send(self, data):
        self.target.feed(data)
        require(self.sink.write(data) == len(data), "Short write to checker")
        return data

    def readline(self, n):
        return self.send(self.source.readline(n))

    def read(self, n):
        return self.send(self.source.read(n))


def stream(base, env, exporter, module, name, checker, threads, *, lean=LEAN, limit=None):
    config = base / "stdin.json"
    config.write_text(
        json.dumps(
            {
                "use_stdin": True,
                "permitted_axioms": AXIOMS,
                "unpermitted_axiom_hard_error": True,
                "num_threads": threads,
                "nat_extension": True,
                "string_extension": True,
            }
        )
    )
    # File-backed diagnostics avoid filling a stderr pipe while writing to stdin.
    with tempfile.TemporaryFile(dir=base) as log:
        with (
            subprocess.Popen(
                [checker, config],
                cwd=base,
                env=env,
                stdin=subprocess.PIPE,
                stdout=log,
                stderr=subprocess.STDOUT,
            ) as check,
            subprocess.Popen(
                [exporter, module, "--", name], cwd=base, env=env, stdout=subprocess.PIPE
            ) as export,
        ):
            try:
                forward = Forward(export.stdout, check.stdin, name)
                stats = describe_stream(forward, limit, lean=lean)
                forward.target.finish()
                require(export.wait() == 0, "lean4export failed")
                check.stdin.close()
                rc = check.wait()
            except BrokenPipeError as exc:
                export.kill()
                with suppress(BrokenPipeError):
                    check.stdin.close()
                check.wait()
                log.seek(0)
                diag = log.read(4096).decode(errors="replace")
                raise ValueError("Checker closed the stream early: " + diag) from exc
            except BaseException:
                export.kill()
                check.kill()
                raise
        log.seek(0)
        message = log.read(4096).decode(errors="replace")
        require(rc == 0, "Nanoda rejected the stream: " + message)
        require(not message.strip(), "Unexpected checker output: " + message)
    return stats


def verify(root, key, nanoda, threads):
    require(threads > 0, "Positive thread count required")
    case, module, name, modules = solution(key)
    base = case.work(root)
    original = prepare(base, case)
    env = environment(base, threads)
    lean = kernel_version(base, env)
    exporter = base / "comparator/.lake/packages/lean4export/.lake/build/bin/lean4export"
    checker = shutil.which(nanoda)
    require(checker is not None, "Pass --nanoda with a path to nanoda_bin")
    checker = Path(checker).resolve()
    version = checked([checker, "--help"], base, env).splitlines()[0]
    require(version.startswith("nanoda_bin "), "Unexpected checker")
    path = checked(["lake", "env", "printenv", "LEAN_PATH"], base / "light", env).strip()
    require(path and "\n" not in path, "Unexpected search path")
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        ctx = env | {"LEAN_PATH": str(work) + os.pathsep + path}
        for rel, data in modules.items():
            src = work / (rel + ".lean")
            src.parent.mkdir(exist_ok=True)
            src.write_bytes(data)
            print("Compiling", rel, flush=True)
            log = checked(["lean", "-o", rel + ".olean", rel + ".lean"], work, ctx)
            require(not log.strip(), "Unexpected Lean output " + log)
        (work / "Axioms.lean").write_text(f"import {module}\n#print axioms {name}\n")
        report = checked(["lean", "Axioms.lean"], work, ctx)
        allowed = attest(report, SimpleNamespace(config={"theorem_names": [name]}))
        print("Streaming", name, "to", version, flush=True)
        data = stream(work, ctx, exporter, module, name, checker, threads)
    require(prepare(base, case) == original and modules == solution(key)[3], "Source changed")
    return {
        "theorem": name,
        "solution_module": module,
        "source_revision": REVISION,
        "source_tree": original["sources_sha256"],
        "modules": {rel: digest(v) for rel, v in modules.items()},
        "lean": lean,
        "lean4export": EXPORTER,
        "checker": version,
        "axioms": allowed,
        "stream": data,
        "verified": STAGES.copy(),
        "scope": SCOPE,
    }


def audit_fields(folder=OUT):
    """Check source digests, the parent record and the archived observation, offline."""
    key = "extension-curvature"
    parent = audit_suite(folder, record=key)[key]
    _, module, name, modules = solution("fields")
    expected = {
        "theorem": name,
        "solution_module": module,
        "source_revision": REVISION,
        "source_tree": parent["sources_sha256"],
        "modules": {rel: digest(v) for rel, v in modules.items()},
        "lean": parent["lean"],
        "lean4export": EXPORTER,
        "checker": parent["external_checker"],
        "axioms": sorted(AXIOMS),
        "stream": OBSERVED,
        "verified": STAGES,
        "scope": SCOPE,
    }
    row = json.loads((folder / "stream-fields.json").read_text())
    require(
        json.dumps(row, sort_keys=True) == json.dumps(expected, sort_keys=True),
        "Inconsistent streamed fields record",
    )
    return row


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name", choices=[*records(), "fields"])
    p.add_argument("--work", type=Path, default=Path("build/december"))
    p.add_argument("--nanoda", default="nanoda_bin")
    p.add_argument("--threads", type=int, default=4)
    p.add_argument("--audit", action="store_true", help="Check archived fields metadata only")
    args = p.parse_args()
    if args.audit:
        if args.name != "fields":
            p.error("--audit requires the archived fields result")
        print("Archived record and sources match", audit_fields()["theorem"])
        return
    row = verify(args.work.resolve(), args.name, args.nanoda, args.threads)
    out = args.work / ("stream-" + args.name + ".json")
    text = json.dumps(row, indent=2, sort_keys=True) + "\n"
    out.write_text(text)
    print(text)


if __name__ == "__main__":
    cli()
