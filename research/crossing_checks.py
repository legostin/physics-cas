"""Run the crossing laboratory and verify archived second-kernel receipts."""

import argparse
import json
from pathlib import Path

from physics_cas import crossing, crossing_lean, lab, workflow
from physics_cas.copy_algebra import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .crossing_inputs import CASES, FLOW, OUT, load, recipe
from .kernel import audit_record

OBSERVATIONS = {
    "blind": {
        "module": "PhysicsCAS.CrossBlind",
        "theorem": "Cross.blind",
        "stream": {
            "bytes": 46527901,
            "lines": 894357,
            "sha256": "b52a39d50661146f70994322038075932efd31d9a2cebb6a029dbc03f425683e",
        },
    },
    "classification": {
        "module": "PhysicsCAS.Crossing",
        "theorem": "Cross.classification",
        "stream": {
            "bytes": 19324760,
            "lines": 381755,
            "sha256": "d254bfdbf64e03c360350efc092e1043c160c992950ee85a3f6a0116208067f4",
        },
    },
    "dictionary": {
        "module": "PhysicsCAS.CrossCartesian",
        "theorem": "Cross.dictionary",
        "stream": {
            "bytes": 22020307,
            "lines": 438640,
            "sha256": "90741d2cbf3e23961ebd9141d3e8332d7347d7fe20dbcbcc7434baae76a8f30f",
        },
    },
    "sampling": {
        "module": "PhysicsCAS.CrossResolve",
        "theorem": "Cross.sampling",
        "stream": {
            "bytes": 51255012,
            "lines": 985327,
            "sha256": "9a8a1d8e75439b3290e0cec1dd32eba136a368d128f3a97d04aac6c33355379e",
        },
    },
    "test": {
        "module": "PhysicsCAS.CrossTest",
        "theorem": "Cross.test",
        "stream": {
            "bytes": 47973265,
            "lines": 924980,
            "sha256": "cd08f2c6481a079d7f23ca5f7f5ae85f51ad589c44b9935aeefbb2eb07491203",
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
        row = crossing.audit(results[name])
        check(data == load(name) and row["status"] == status)
        source = crossing_lean.certificate(row)
        if lean:
            print(name, verify(source, theorem=THEOREM, also=crossing_lean.LEMMAS), flush=True)
        lab.write_file(folder / (name + ".lean"), source)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(results["gap"]["axes"] == results["repeat"]["axes"])
    check(results["partial"]["counterexamples"][0]["values"] == [4, 5])
    check(results["predict"]["if_pair"] == results["open"]["if_pair"])
    check(results["cross"]["window"] == {"closed": "0", "open": "1/2"})
    lab.write_file(folder / "crossing.json", lab.encode(flow))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
