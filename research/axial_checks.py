"""Run the trace laboratory and verify archived second-kernel receipts."""

import argparse
import json
from pathlib import Path

from physics_cas import lab, trace, trace_lean, workflow
from physics_cas.copy_algebra import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .axial_inputs import CASES, FLOW, OUT, ROOT, load, recipe
from .kernel import audit_record

OBSERVATIONS = {
    "waves": {
        "module": "PhysicsCAS.AxialWaves",
        "theorem": "Cross.Axial.free_classification",
        "stream": {
            "bytes": 87496674,
            "lines": 1685592,
            "sha256": "d8bb4cde6e34e7220cdd64b2d3b1b4ae3d75e747228ec13edeb95446bb859a3c",
        },
    },
    "axial": {
        "module": "PhysicsCAS.Axial",
        "theorem": "Cross.Axial.classification",
        "stream": {
            "bytes": 80945443,
            "lines": 1553385,
            "sha256": "a55bd6f8dfe71e3c62ce3ec284ab16ca7a540ba1955d9185e0711c04594715da",
        },
    },
    "criterion": {
        "module": "PhysicsCAS.Trace",
        "theorem": "Cross.Trace.criterion",
        "stream": {
            "bytes": 10174735,
            "lines": 194364,
            "sha256": "57ee84c4c049f5fb3a921d90d961a797ce1bf1d8b131a7fbb4bca7e2b310b316",
        },
    },
    "automatic": {
        "module": "PhysicsCAS.TraceAxial",
        "theorem": "Cross.Axial.automatic_pair",
        "stream": {
            "bytes": 62277443,
            "lines": 1284405,
            "sha256": "3eb24b03ab927d9b202c8d2da881e179ab171cacf44106f54e584122e3fbe2e1",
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
        row = trace.audit(results[name])
        check(data == load(name) and row["status"] == status)
        if status != "unresolved":
            source = trace_lean.certificate(row)
            if name == "wave":
                check(source == (ROOT / "PhysicsCAS/TraceWave.lean").read_text())
            if lean:
                print(name, verify(source, theorem=THEOREM, also=trace_lean.LEMMAS), flush=True)
            lab.write_file(folder / (name + ".lean"), source)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(results["wave"]["exceptions"] == "1" and len(results["wave"]["branches"]) == 2)
    check([b["result"] for b in results["wave"]["branches"]] == ["removed", "removed"])
    check(results["node"]["exceptions"] == "k")
    check(results["repeated"]["survivors"] == "value")
    check(results["conditional"]["exceptions"] == "k")
    check(trace.observe(results["pilot"], {"degree": 4}) == results["wave"])
    lab.write_file(folder / "trace.json", lab.encode(flow))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
