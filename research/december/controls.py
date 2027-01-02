"""Small live controls showing why both a theorem comparison and a kernel matter."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace

from .source import AXIOMS, CASES, prepare, require
from .verify import (
    checked,
    constants,
    driver,
    environment,
    external,
    kernel_version,
    target_list,
)


def run(base, nanoda):
    prepare(base, CASES["focus"])
    env = environment(base, 2)
    comp = base / "comparator"
    exporter = comp / ".lake/packages/lean4export/.lake/build/bin/lean4export"
    checks = {}
    result = {"lean": kernel_version(base, env), "permitted_axioms": AXIOMS, "controls": checks}
    config = CASES["focus"].config | {
        "challenge_module": "Task",
        "solution_module": "Answer",
        "theorem_names": ["Mini.checked"],
    }
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        (work / "config.json").write_text(json.dumps(config))
        names = target_list(comp, work, SimpleNamespace(config=config), env)
        context = env | {"LEAN_PATH": str(work)}

        def build(name, n, proof, extra=""):
            text = (
                "namespace Mini\n"
                f"def v : Nat := {n}\n" + extra + f"theorem checked : v = {n} := by {proof}\n"
                "end Mini\n"
            )
            (work / (name + ".lean")).write_text(text)
            checked(["lean", "-o", name + ".olean", name + ".lean"], work, context)
            target = "challenge" if name == "Task" else "solution"
            with (work / (target + ".ndjson")).open("wb") as f:
                subprocess.run(
                    [exporter, name, "--", *names], cwd=work, env=context, check=True, stdout=f
                )

        build("Task", 1, "sorry")
        for key, n, proof, extra, bad in [
            ("valid", 1, "rfl", "", None),
            ("other_valid_statement", 2, "rfl", "", None),
            ("placeholder", 1, "sorry", "", "sorryAx"),
            ("extra_axiom", 1, "exact extra", "axiom extra : v = 1\n", "Mini.extra"),
        ]:
            build("Answer", n, proof, extra)
            log = driver(comp, work, env, "compare", reject=key != "valid")
            if key == "valid":
                constants(log)
            elif bad:
                require(
                    "STATEMENTS_MATCH" in log.splitlines()
                    and f"Illegal axiom detected: '{bad}'" in log,
                    "Expected an axiom failure",
                )
            else:
                require(
                    "Challenge and solution theorem statement do not match: 'Mini.checked'" in log,
                    "Expected a mismatch",
                )
            result["external_checker"] = external(work, env, nanoda, illegal=bad)
            checks[key] = {
                "comparator_accepted": key == "valid",
                "nanoda_accepted": bad is None,
                "axiom_rejected": bad,
            }
    return result


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path("build/december"))
    parser.add_argument("--nanoda", default="nanoda_bin")
    args = parser.parse_args()
    base = args.work.resolve()
    data = json.dumps(run(base, args.nanoda), indent=2, sort_keys=True) + "\n"
    (base / "controls.json").write_text(data)
    print(data)


if __name__ == "__main__":
    cli()
