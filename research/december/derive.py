"""Verify our two applications against the original task and solution separately.

The Lean application and the generic diagonal lemma are identical on both
sides. The only substitution is a top-level import of the original problem
in place of the solution. The problem contains the placeholder, which must
be rejected in the negative control even when reached via our corollary.
"""

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace

from .source import CASES, HERE, prepare, require
from .verify import attest, checked, environment, kernel_version, replay, target_list

ROOT = HERE.parents[1]
LEMMA = ROOT / "PhysicsCAS/GrowingTests.lean"
APPLICATIONS = {"focus": ("Focus", "growingOptics"), "ent": ("Entropy", "growingEntropy")}


def material(case):
    name, theorem = APPLICATIONS[case.folder]
    raw = (HERE / (name + ".lean")).read_bytes()
    header = b"public import " + case.config["solution_module"].encode() + b"\n"
    require(raw.count(header) == 1, "Expected exactly one declaration importing the solution")
    problem = raw.replace(
        header, b"public import " + case.config["challenge_module"].encode() + b"\n"
    )
    config = case.config | {
        "challenge_module": "Claim" + name,
        "solution_module": "Proof" + name,
        "theorem_names": ["PhysicsCAS.December." + theorem],
    }
    return config, {"challenge": problem, "solution": raw}


def build(base, case, env, folder, record):
    cfg, src = material(case)
    comp = base / "comparator"
    exporter = comp / ".lake/packages/lean4export/.lake/build/bin/lean4export"
    folder.mkdir(exist_ok=True)
    (folder / "config.json").write_text(json.dumps(cfg, indent=2))
    proxy = SimpleNamespace(config=cfg)
    names = target_list(comp, folder, proxy, env)
    path = checked(["lake", "env", "printenv", "LEAN_PATH"], base / "light", env).strip()
    require(path and "\n" not in path, "Unexpected Lean search path")
    shared = LEMMA.read_bytes()
    record["generic_lemma_sha256"] = hashlib.sha256(shared).hexdigest()
    record["source_theorem"] = case.config["theorem_names"][0]
    record["theorem"] = cfg["theorem_names"][0]
    record["application_sha256"] = {
        side: hashlib.sha256(data).hexdigest() for side, data in src.items()
    }

    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        ctx = env | {"LEAN_PATH": str(work) + os.pathsep + path}

        def compile_one(name, text):
            source = work / (name + ".lean")
            source.parent.mkdir(exist_ok=True)
            source.write_bytes(text)
            log = checked(["lean", "-o", name + ".olean", name + ".lean"], work, ctx)
            require(not log.strip(), "Unexpected diagnostics: " + log)

        compile_one("PhysicsCAS/GrowingTests", shared)
        for side, data in src.items():
            mod = cfg[side + "_module"]
            print("Checking", mod, flush=True)
            compile_one(mod, data)
            name = cfg["theorem_names"][0]
            (work / "Report.lean").write_text(f"import {mod}\n#print axioms {name}\n")
            axioms = checked(["lean", "Report.lean"], work, ctx)
            if side == "solution":
                record["axioms"] = attest(axioms, proxy)
            else:
                require("sorryAx" in axioms, "The challenge dependency must reach the placeholder")
                record["problem_reaches_placeholder"] = True
            print("Exporting", mod, flush=True)
            dest = folder / (side + ".ndjson")
            file = dest.with_suffix(".partial")
            with file.open("wb") as f:
                subprocess.run(
                    [exporter, mod, "--", *names], cwd=work, env=ctx, stdout=f, check=True
                )
            file.replace(dest)
    require(
        LEMMA.read_bytes() == shared and material(case) == (cfg, src),
        "Application changed during build",
    )


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("case", choices=APPLICATIONS)
    p.add_argument("--nanoda", default="nanoda_bin")
    p.add_argument("--work", type=Path, default=Path("build/december"))
    p.add_argument("--threads", type=int, default=3)
    args = p.parse_args()
    require(args.threads > 0, "Expected a positive number of threads")
    base = args.work.resolve()
    case = CASES[args.case]
    folder = base / ("application-" + args.case)
    env = environment(base, args.threads)
    record = prepare(base, case)
    record["lean"] = kernel_version(base, env)
    build(base, case, env, folder, record)
    require(prepare(base, case).items() <= record.items(), "Upstream sources changed during build")
    replay(base / "comparator", folder, env, args.nanoda, record)
    record["method"] = (
        "Fresh compilation of Physics CAS corollary on both import graphs, then replay."
    )
    text = json.dumps(record, indent=2, sort_keys=True) + "\n"
    (folder / "report.json").write_text(text)
    print(text)


if __name__ == "__main__":
    cli()
