"""Check the consistency of the small archived records.

No Lean execution. With --work also compare source bytes and the raw exports
on disk. Reverification of proofs is a separate, substantially heavier step.
"""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from .derive import APPLICATIONS, LEMMA, ROOT, material
from .source import (
    AXIOMS,
    CASES,
    COMPARATOR,
    EXPORTER,
    HERE,
    LEAN,
    MATHLIB,
    REVISION,
    prepare,
    require,
)
from .verify import MARKERS, describe, describe_stream

OUT = ROOT / "reports/december"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate(case, row, *, derived=False, extension=None):
    expected = {
        "source_revision": REVISION,
        "case": case.title,
        "module_count": len(case.sources()),
        "lean": LEAN,
        "lean4export": EXPORTER,
        "comparator": COMPARATOR,
        "driver_sha256": digest((HERE / "Check.lean").read_bytes()),
        "theorem": case.config["theorem_names"][0],
        "axioms": sorted(AXIOMS),
        "negative_control_rejected": "sorryAx",
        "verified": [*MARKERS, "NANODA_ACCEPTED"],
        "external_checker": "nanoda_bin 0.4.31",
    }
    if extension is not None:
        require(
            not derived
            and set(extension)
            == {
                "theorem",
                "question",
                "question_origin",
                "module_sha256",
                "extension_config_sha256",
            },
            "Invalid extension metadata",
        )
        expected.update(extension)
    elif derived:
        config, data = material(case)
        expected.update(
            source_theorem=expected["theorem"],
            theorem=config["theorem_names"][0],
            generic_lemma_sha256=digest(LEMMA.read_bytes()),
            application_sha256={k: digest(v) for k, v in data.items()},
        )
        require(row.get("problem_reaches_placeholder") is True, "Missing control")
    else:
        require(row.get("lake_build_and_fresh_export") is True, "Expected new build and export")
    for k, v in expected.items():
        require(row.get(k) == v, "Inconsistent report field " + k)
    require("No Landrun isolation" in row["scope"], "Missing scope")
    require(row["dependency_revisions"]["mathlib"] == MATHLIB, "Mathlib changed")
    for k in ["sources_sha256", "challenge_sha256", "config_sha256"]:
        require(re.fullmatch("[0-9a-f]{64}", row[k]), "Invalid digest")
    for side in ["challenge", "solution"]:
        summary = row[side]
        require(
            set(summary) == {"constants", "bytes", "lines", "sha256"}, "Export metadata changed"
        )
        require(0 < summary["constants"] < summary["lines"] < summary["bytes"], "Invalid size")
        require(re.fullmatch("[0-9a-f]{64}", summary["sha256"]), "Invalid export digest")


def audit(case, folder, *, derived=False, base=None):
    key = ("application-" if derived else "") + case.folder
    row = json.loads((folder / (key + ".json")).read_text())
    validate(case, row, derived=derived)
    if base:
        require(prepare(base, case).items() <= row.items(), "Checkout differs from archived report")
        for side in ["challenge", "solution"]:
            data = describe(base / key / (side + ".ndjson"))
            require(data.items() <= row[side].items(), "Export differs from archived report")
    return row


def controls(row):
    require(row["lean"] == LEAN and row["permitted_axioms"] == AXIOMS, "Wrong control settings")
    require(row["external_checker"] == "nanoda_bin 0.4.31", "Different checker")
    expect = {
        "valid": (True, True, None),
        "other_valid_statement": (False, True, None),
        "placeholder": (False, False, "sorryAx"),
        "extra_axiom": (False, False, "Mini.extra"),
    }
    require(row["controls"].keys() == expect.keys(), "Missing control")
    for key, (c, n, a) in expect.items():
        item = row["controls"][key]
        require(
            item["comparator_accepted"] is c
            and item["nanoda_accepted"] is n
            and item["axiom_rejected"] == a,
            "Unexpected result for " + key,
        )


def records():
    from .extend import PROJECTS

    return sorted(
        [*CASES, *("application-" + k for k in APPLICATIONS), *("extension-" + k for k in PROJECTS)]
    )


def verify(folder=OUT, base=None, *, record=None):
    from .extend import PROJECTS, audit_extension

    require(record is None or record in records(), "Unknown December record")
    controls(json.loads((folder / "controls.json").read_text()))
    rows = {}
    for key, case in CASES.items():
        derived = "application-" + key
        if record is not None and record not in (key, derived):
            continue
        workspace = case.work(base) if base else None
        original = audit(case, folder, base=workspace if record != derived else None)
        if record != derived:
            rows[key] = original
        if key in APPLICATIONS and record != key:
            result = audit(case, folder, derived=True, base=workspace)
            for k in (
                "sources_sha256",
                "challenge_sha256",
                "config_sha256",
                "line_feeds",
                "bytes",
                "dependency_revisions",
            ):
                require(original[k] == result[k], "Upstream inputs differ between checks")
            rows[derived] = result

    for name, project in PROJECTS.items():
        label = "extension-" + name
        if record is None or record == label:
            rows[label] = audit_extension(name, folder, project.case.work(base) if base else None)
    return rows


def compressed(row, folder):
    """Validate uncompressed bytes without creating multi-GB staging files."""
    for side in ("challenge", "solution"):
        path = folder / (side + ".ndjson.zst")
        with subprocess.Popen(["zstd", "-qdc", "--", path], stdout=subprocess.PIPE) as proc:
            try:
                raw = describe_stream(proc.stdout, limit=row[side]["bytes"])
            finally:
                proc.stdout.close()
            require(proc.wait() == 0, "Could not decompress " + path.name)
        require(raw.items() <= row[side].items(), "Export differs from archived report")


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--record", choices=records(), help="Check only this proof and its metadata"
    )
    paths = parser.add_mutually_exclusive_group()
    paths.add_argument("--work", type=Path)
    paths.add_argument("--zstd-dir", type=Path, help="Stream both compressed exports of one record")
    args = parser.parse_args()
    if args.zstd_dir and not args.record:
        parser.error("--zstd-dir requires --record")
    rows = verify(base=args.work.resolve() if args.work else None, record=args.record)
    if args.zstd_dir:
        compressed(rows[args.record], args.zstd_dir.resolve())
    scope = " and local sources/exports" if args.work else ""
    if args.zstd_dir:
        scope = " and decompressed exports"
    print("Consistent records" + scope + ". No proof replay performed.")


if __name__ == "__main__":
    cli()
