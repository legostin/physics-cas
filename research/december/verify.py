"""Replay selected December 31 Lean exports without a Landrun sandbox.

Run only on trusted checkouts or inside your own isolated environment. The
Comparator and lean4export sources are unmodified. Check.lean calls their
in-process verification functions on the two exports. A separate process
checks the solution export with Nanoda.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from .source import AXIOMS, CASES, HERE, LEAN, TOOLCHAIN, prepare, require

LIBS = [
    ".lake/packages/lean4export/.lake/build/lib/liblean4export_Export",
    ".lake/packages/lean4export/.lake/build/lib/lean/lean4export_Export_Parse",
    ".lake/build/lib/libComparator_Comparator",
    ".lake/build/lib/lean/Comparator_Main",
]
MARKERS = ("STATEMENTS_MATCH", "AXIOMS_ALLOWED", "LEAN_REPLAY_ACCEPTED")


def environment(base, threads):
    env = os.environ.copy()
    for k in (
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LEAN_SYSROOT",
        "LAKE_HOME",
        "LEAN_OPTS",
        "LEAN_PLUGIN_PATH",
    ):
        env.pop(k, None)
    return env | {
        "LEAN_ABORT_ON_PANIC": "1",
        "LEAN_NUM_THREADS": str(threads),
        "MATHLIB_NO_CACHE_ON_UPDATE": "1",
        "MATHLIB_CACHE_DIR": str(base / "mcache"),
        "ELAN_TOOLCHAIN": TOOLCHAIN,
        "GIT_TERMINAL_PROMPT": "0",
    }


def checked(args, path, env, *, reject=False):
    result = subprocess.run(
        args,
        cwd=path,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    if (result.returncode != 0) != reject or result.returncode < 0:
        raise RuntimeError(
            f"Unexpected exit {result.returncode} from {args[0]}\n{result.stdout[-3000:]}"
        )
    return result.stdout


def kernel_version(base, env):
    version = checked(["lean", "--version"], base, env)
    require(LEAN in version and "4.34.1" in version, "Wrong Lean version")
    return LEAN


def driver(comp, folder, env, phase, *, reject=False):
    paths = [
        comp / ".lake/build/lib/lean",
        comp / ".lake/packages/lean4export/.lake/build/lib/lean",
    ]
    context = env | {
        "LEAN_PATH": os.pathsep.join(map(str, paths)),
        "REPLAY_PATH": str(folder),
        "REPLAY_PHASE": phase,
    }
    suffix = ".dylib" if sys.platform == "darwin" else ".so"
    libs = [comp / (k + suffix) for k in LIBS]
    options = ["--load-dynlib=" + str(f) for f in libs] if all(f.exists() for f in libs) else []
    return checked(["lean", "-s65536", *options, HERE / "Check.lean"], comp, context, reject=reject)


def tools(base, env, cache):
    comp = base / "comparator"
    if cache:
        subprocess.run(
            ["lake", "exe", "cache", "get", "Mathlib"], cwd=base / "light", env=env, check=True
        )
    subprocess.run(
        ["lake", "build", "lean4export"],
        cwd=comp / ".lake/packages/lean4export",
        env=env,
        check=True,
    )
    subprocess.run(
        ["lake", "build", "+Export.Parse:dynlib", "+Main:dynlib"], cwd=comp, env=env, check=True
    )


def compile_project(base, case, env):
    for name in ["challenge_module", "solution_module"]:
        subprocess.run(
            ["lake", "build", case.config[name]], cwd=base / "light", env=env, check=True
        )


def target_list(comp, folder, case, env):
    driver(comp, folder, env, "targets")
    names = (folder / "targets.txt").read_text().splitlines()
    expected = {"Quot", "Quot.mk", "Quot.lift", "Quot.ind", *AXIOMS, *case.config["theorem_names"]}
    require(
        expected <= set(names) and len(names) == len(set(names)), "Missing or duplicated targets"
    )
    return names


def export(base, case, env):
    work = base / case.folder
    comp = base / "comparator"
    names = target_list(comp, work, case, env)
    exe = comp / ".lake/packages/lean4export/.lake/build/bin/lean4export"
    for side in ("challenge", "solution"):
        module = case.config[side + "_module"]
        print("Exporting", module, flush=True)
        dest = work / (side + ".ndjson")
        tmp = dest.with_suffix(".partial")
        with tmp.open("wb") as f:
            subprocess.run(
                ["lake", "env", exe, module, "--", *names],
                cwd=base / "light",
                env=env,
                stdout=f,
                check=True,
            )
        tmp.replace(dest)


def describe_stream(f, limit=None, *, lean=LEAN):
    """Single pass over an export, including non-seekable decompression streams."""
    first = f.readline(2**20)
    require(first.endswith(b"\n"), "Incomplete or oversized export header")
    require(limit is None or len(first) <= limit, "Export header is larger than recorded")
    header = json.loads(first)["meta"]
    require(
        header["lean"]["githash"] == lean and header["format"]["version"] == "3.1.0",
        "Unexpected metadata",
    )
    h = hashlib.sha256(first)
    lines, size, tail = 1, len(first), first[-1:]
    while chunk := f.read(2**20):
        lines += chunk.count(b"\n")
        size += len(chunk)
        require(limit is None or size <= limit, "Export is larger than recorded")
        h.update(chunk)
        tail = chunk[-1:]
    require(lines > 1 and tail == b"\n", "Incomplete export")
    return {"lines": lines, "bytes": size, "sha256": h.hexdigest()}


def describe(path):
    with path.open("rb") as f:
        return describe_stream(f)


def attest(text, case):
    name = case.config["theorem_names"][0]
    m = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]", text)
    require(
        len(m) == 1 and sorted(x.strip() for x in m[0].split(",")) == sorted(AXIOMS),
        "Unexpected #print axioms output",
    )
    return sorted(AXIOMS)


def constants(log):
    rows = log.splitlines()
    require(not any(t in log for t in ("Illegal axiom", "error:", "PANIC")), "Unexpected error")
    require(all(rows.count(m) == 1 for m in MARKERS), "Incomplete Comparator result")
    require([m for m in rows if m in MARKERS] == list(MARKERS), "Unexpected stage order")
    counts = {}
    for side in ("challenge", "solution"):
        n = re.findall(r"^Parsed " + side + r"\.ndjson · (\d+) constants$", log, re.MULTILINE)
        require(len(n) == 1 and int(n[0]) > 0, "Invalid number of constants")
        counts[side] = int(n[0])
    return counts


def axiom_check(base, case, env):
    title = case.config["solution_module"]
    names = case.config["theorem_names"]
    text = "import " + title + "\n\n" + "".join("#print axioms " + s + "\n" for s in names)
    with tempfile.TemporaryDirectory(dir=base) as d:
        f = Path(d) / "Report.lean"
        f.write_text(text)
        return attest(checked(["lake", "env", "lean", f], base / "light", env), case)


def negative(comp, work, env):
    # A bogus solution with precisely the correct statement. Do not build
    # any new Lean code for this test. Reuse the task with its placeholder.
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        for name in ("config.json", "targets.txt", "challenge.ndjson"):
            (scratch / name).symlink_to(work / name)
        (scratch / "solution.ndjson").symlink_to(work / "challenge.ndjson")
        output = driver(comp, scratch, env, "compare", reject=True)
        require(
            "STATEMENTS_MATCH" in output.splitlines()
            and "Illegal axiom detected: 'sorryAx'" in output
            and "LEAN_REPLAY_ACCEPTED" not in output,
            "Negative control rejected for the wrong reason",
        )
    return "sorryAx"


def external(work, env, nanoda, *, illegal=None):
    exe = shutil.which(nanoda)
    require(exe is not None, "Pass --nanoda with a path to nanoda_bin")
    exe = Path(exe).resolve()
    version = checked([exe, "--help"], work, env).splitlines()[0]
    require(version.startswith("nanoda_bin "), "Expected the Nanoda checker")
    data = {
        "use_stdin": False,
        "export_file_path": str(work / "solution.ndjson"),
        "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": True,
        "num_threads": 4,
        "nat_extension": True,
        "string_extension": True,
    }
    config = work / "nanoda.json"
    config.write_text(json.dumps(data))
    output = checked([exe, config], work, env, reject=illegal is not None)
    if illegal is not None:
        require(
            f'export file declares unpermitted axiom "{illegal}"' in output,
            "Unexpected external checker failure",
        )
    return version


def check_exports(base, case, env, nanoda):
    record = prepare(base, case)
    record["lean"] = kernel_version(base, env)
    record["theorem"] = case.config["theorem_names"][0]
    record["axioms"] = axiom_check(base, case, env)
    return replay(base / "comparator", base / case.folder, env, nanoda, record)


def replay(comp, folder, env, nanoda, record):
    print(record["theorem"], record["axioms"], flush=True)
    for side in ("challenge", "solution"):
        record[side] = describe(folder / (side + ".ndjson"))
    record["negative_control_rejected"] = negative(comp, folder, env)
    print("Replaying in Comparator", flush=True)
    log = driver(comp, folder, env, "compare")
    print(log, flush=True)
    for name, count in constants(log).items():
        record[name]["constants"] = count
    record["verified"] = list(MARKERS)
    print("Checking independently in Nanoda", flush=True)
    record["external_checker"] = external(folder, env, nanoda)
    record["verified"].append("NANODA_ACCEPTED")
    record["scope"] = (
        "Local Comparator library and separate Nanoda run. No Landrun isolation. Physical assumptions require separate review."
    )
    record["driver_sha256"] = hashlib.sha256((HERE / "Check.lean").read_bytes()).hexdigest()
    return record


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("case", choices=CASES)
    p.add_argument("--work", type=Path, default=Path("build/december"))
    p.add_argument(
        "--stage", choices=["all", "prepare", "audit", "compile", "export", "verify"], default="all"
    )
    p.add_argument("--nanoda", default="nanoda_bin")
    p.add_argument("--threads", type=int, default=4)
    p.add_argument("--no-cache", action="store_true")
    args = p.parse_args()
    require(args.threads > 0, "Positive thread count required")
    case = CASES[args.case]
    base = case.work(args.work.resolve())
    env = environment(base, args.threads)
    phase = args.stage
    record = prepare(base, case, phase in ("all", "prepare"))
    print(json.dumps(record, indent=2, sort_keys=True), flush=True)
    if phase in ("prepare", "audit"):
        return
    kernel_version(base, env)
    if phase in ("all", "compile"):
        tools(base, env, not args.no_cache)
        compile_project(base, case, env)
    if phase in ("all", "export"):
        export(base, case, env)
    if phase in ("all", "verify"):
        record = check_exports(base, case, env, args.nanoda)
        record["lake_build_and_fresh_export"] = phase == "all"
        text = json.dumps(record, indent=2, sort_keys=True) + "\n"
        (base / case.folder / "report.json").write_text(text)
        print(text)


if __name__ == "__main__":
    cli()
