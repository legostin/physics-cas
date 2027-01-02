"""Second-kernel check of one local theorem, retaining no raw export.

Run in the project's Lake environment, only on trusted code. The comparison
with an independently written statement in research.december.verify is a
different check. Here the user selects the target by module and theorem name.
"""

import argparse
import json
import os
import re
import shutil
import tempfile
from pathlib import Path

from physics_cas.lean import audit

from .december.audit import digest
from .december.source import require
from .december.stream import stream
from .december.verify import checked

ROOT = Path(__file__).resolve().parents[1]
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
IDENT = r"[A-Za-z][A-Za-z0-9_']*"
MODULE = r"PhysicsCAS(?:\." + IDENT + r")+"
TARGET = IDENT + r"(?:\." + IDENT + r")*"
IMPORTS = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(" + MODULE + r")\s*$", re.MULTILINE)
SCOPE = "Local single-target Lean export. No independent statement comparison or Landrun."
STAGES = ["LEAN_AXIOMS_ALLOWED", "TARGET_THEOREM_LAST", "NANODA_STDIN_ACCEPTED"]


def sources(module):
    """Record the local files referenced by explicit PhysicsCAS imports."""
    require(re.fullmatch(MODULE, module), "Use a local PhysicsCAS module name")
    pending = [module]
    result = {}
    while pending:
        m = pending.pop()
        if m in result:
            continue
        path = ROOT.joinpath(*m.split(".")).with_suffix(".lean")
        require(path.resolve() == path and path.is_file(), "Missing or indirect source " + m)
        data = path.read_bytes()
        result[m] = digest(data)
        pending.extend(IMPORTS.findall(data.decode()))
    return result


def targets(module, theorem):
    require(isinstance(module, str) and re.fullmatch(MODULE, module), "Unsupported module")
    require(isinstance(theorem, str) and re.fullmatch(TARGET, theorem), "Unsupported target")


def run(module, theorem, threads=2):
    targets(module, theorem)
    require(threads > 0, "Expected a positive thread count")
    files = sources(module)
    env = os.environ | {"LEAN_NUM_THREADS": str(threads)}
    require("LEAN_PATH" in env, "Use scripts/kernel inside the project")
    for exe in ("lean", "leanexport", "nanoda_bin"):
        require(shutil.which(exe), "Missing " + exe)
    version = checked(["lean", "--version"], ROOT, env)
    require(LEAN in version and "4.37.1" in version, "Unexpected Lean version")
    checker = checked(["nanoda_bin", "--help"], ROOT, env).splitlines()[0]
    require(checker.startswith("nanoda_bin "), "Unexpected checker")
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as d:
        tmp = Path(d)
        src = tmp / "Check.lean"
        src.write_text(f"import {module}\n#print axioms {theorem}\n")
        allowed = audit(checked(["lean", str(src)], ROOT, env), theorem)
        stats = stream(tmp, env, "leanexport", module, theorem, "nanoda_bin", threads, lean=LEAN)
    require(files == sources(module), "Sources changed during verification")
    return {
        "module": module,
        "theorem": theorem,
        "sources": files,
        "lean": LEAN,
        "checker": checker,
        "axioms": allowed,
        "stream": stats,
        "scope": SCOPE,
        "verified": STAGES.copy(),
    }


def audit_record(row, module, theorem, observation):
    """Check the shape, local source hashes and a separately recorded stream.

    This compares an archived observation. Only run() invokes both kernels.
    """
    targets(module, theorem)
    require(
        type(row) is dict
        and set(row)
        == {
            "module",
            "theorem",
            "lean",
            "scope",
            "sources",
            "stream",
            "checker",
            "axioms",
            "verified",
        },
        "Unexpected report fields",
    )
    require(row["module"] == module and row["theorem"] == theorem, "Target changed")
    require(
        row["lean"] == LEAN and row["scope"] == SCOPE and row["verified"] == STAGES, "Wrong scope"
    )
    require(row["sources"] == sources(module), "Stale or mismatched local sources")
    require(row["checker"] == "nanoda_bin 0.4.31", "Different checker")
    require(row["axioms"] == ["Classical.choice", "Quot.sound", "propext"], "Different axiom set")
    require(
        json.dumps(row["stream"], sort_keys=True) == json.dumps(observation, sort_keys=True),
        "Different recorded stream",
    )
    return row


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("module")
    p.add_argument("theorem")
    p.add_argument("--threads", type=int, default=2)
    p.add_argument("--json", type=Path)
    args = p.parse_args()
    row = run(args.module, args.theorem, args.threads)
    text = json.dumps(row, indent=2, sort_keys=True) + "\n"
    if args.json:
        args.json.parent.mkdir(exist_ok=True, parents=True)
        args.json.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    cli()
