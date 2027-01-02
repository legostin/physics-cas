"""Run the separate laboratory and verify archived second-kernel receipts."""

import argparse
import json
from pathlib import Path

from physics_cas import lab, separate, separate_lean, workflow
from physics_cas.copy_algebra import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .duo_inputs import CASES, FLOW, OUT, load, recipe
from .kernel import audit_record

OBSERVATIONS = {
    "rank": {
        "module": "PhysicsCAS.DuoRank",
        "theorem": "Cross.Duo.rank_classification",
        "stream": {
            "bytes": 59218119,
            "lines": 1134277,
            "sha256": "c9948c86871f95947af9825d44daf78160d53ff75a142f6d0cd56aa6c3c64ebb",
        },
    },
    "counts": {
        "module": "PhysicsCAS.DuoBounds",
        "theorem": "Cross.Duo.counts",
        "stream": {
            "bytes": 66196170,
            "lines": 1273209,
            "sha256": "498c3d36c10545791b7cb02a677aa31ca3cad5ce21747f10a30ca0c9f4109a15",
        },
    },
    "classification": {
        "module": "PhysicsCAS.DuoClassification",
        "theorem": "Cross.Duo.classification",
        "stream": {
            "bytes": 21092651,
            "lines": 417456,
            "sha256": "4d0bf9951fbd945d8399d9b218b97150a960308c544415355f8ac469cc3ecae6",
        },
    },
    "one": {
        "module": "PhysicsCAS.DuoOne",
        "theorem": "Cross.Duo.partial_classification",
        "stream": {
            "bytes": 25124613,
            "lines": 501863,
            "sha256": "99607d8c04b22fe5ceffdf5123709aa60f7dc5c291f9ee46f8b285054ef9f836",
        },
    },
    "criterion": {
        "module": "PhysicsCAS.Separate",
        "theorem": "Cross.Separate.criterion",
        "stream": {
            "bytes": 13866551,
            "lines": 267169,
            "sha256": "3bb7ce92ae769d339c57ec2bcdf5e81296079bbc371fc12c067bab2c52dc444c",
        },
    },
}


def archived(name, row):
    ref = OBSERVATIONS[name]
    return audit_record(row, ref["module"], ref["theorem"], ref["stream"])


def run(folder, lean=False):
    check(FLOW.read_text() == recipe())
    for name in OBSERVATIONS:
        archived(name, json.loads((OUT / f"{name}.json").read_text()))
    flow = workflow.run(FLOW)
    results = flow["results"]
    check(results.keys() == CASES.keys())
    for name, (_, data, status) in CASES.items():
        row = separate.audit(results[name])
        check(data == load(name) and row["status"] == status)
        source = separate_lean.certificate(row)
        if lean:
            print(name, verify(source, theorem=THEOREM, also=separate_lean.LEMMAS), flush=True)
        lab.write_file(folder / (name + ".lean"), source)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(
        results["ratio"]["candidates"][0]["individual"]
        == {"kind": "iff", "necessary_zero": ["k", "l"]}
    )
    check(
        results["source"]["candidates"][0]["individual"] == {"kind": "iff", "necessary_zero": ["m"]}
    )
    check(results["constant"]["dependence"][0]["kind"] == "constant")
    check(results["masked"]["laws"] == [["-1", "1"]])
    check(len(results["discover"]["laws"]) == 4)
    lab.write_file(folder / "separate.json", lab.encode(flow))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
