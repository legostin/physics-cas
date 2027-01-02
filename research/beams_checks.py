"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from pathlib import Path

from physics_cas import beams_lean, lab, workflow
from physics_cas.beams import check
from physics_cas.beams_check import verify as inspect
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .beams_inputs import FLOW, cases, inputs, load, recipe, updates
from .beams_numerics import control
from .pulses_audit import geometry

PROOFS = list(inputs())


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    for record in results.values():
        inspect(record)
    r = results["demo"]
    check(r["selected"] == ["5/8", "15/8", "9/4", "21/8", "29/8"])
    check(r["max_gap"] == "3/8" and len(r["packing"]) == 6 and r["subdivisions"] == [2, 4, 2])
    check(results["single"]["max_gap"] == "3/4" and results["thirds"]["max_gap"] == "4/3")
    check(results["empty"]["max_gap"] == "4" and results["covered"]["selected"] == [])
    check(results["nested"]["max_gap"] == "1/2" and results["contact"]["max_gap"] == "0")
    check(results["design"]["tuning"] == ["0", "2/35"])
    check(results["edge"]["budget_lower_closed"] == results["edge"]["budget_upper_open"])
    check(
        results["weak"]["first_integer"] == 35
        and results["fractional"]["tuning"] == ["0", "10/163"]
    )
    check(results["smaller"]["tuning"] is None)
    return {"geometry": geometry(), "integration": control()}


def run(folder, lean=False):
    from .beams_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "beams.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "coverage.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = beams_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=beams_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
