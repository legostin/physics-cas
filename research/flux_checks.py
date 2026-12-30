"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import flux_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .flux_audit import audit
from .flux_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "control",
    "origin",
    "middle",
    "near",
    "runaway",
    "other",
    "before",
    "odd",
    "shift",
    "wrong",
    "different",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    check(results["middle"]["flux"] == results["shift"]["flux"])
    check(results["middle"]["raw"] == results["demo"]["rows"][1]["raw"])
    check(results["origin"]["raw"] == results["near"]["rows"][0]["raw"])
    check(results["runaway"]["zero_runaway"] == [79860])
    for name, trial, k in (("demo", "control", 1), ("near", "other", 0)):
        z = results[trial]
        check(z["rows"][z["allowed"]] == results[name]["rows"][k])
        check(z["rows"][1 - z["allowed"]]["raw"] is None)
        check(Q(z["same_minus_opposite"][0]) > 0)
        check(all(Q(row["proof"]["wall_floor"]) > 0 for row in z["rows"]))
    return audit(results)


def run(folder, lean=False):
    from .flux_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "flux.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "steps.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = flux_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=flux_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
