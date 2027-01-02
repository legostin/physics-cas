"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from pathlib import Path

from physics_cas import lab, pulses_lean, workflow
from physics_cas.lean import verify
from physics_cas.pulses import check
from physics_cas.synthesis_lean import THEOREM

from .pulses_audit import audit
from .pulses_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = list(inputs())


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    demo = results["demo"]
    check(demo["first"] == 2 and demo["search"][-1]["traces"] == [["0", "0"]])
    check(demo["wave"]["closed_error_Ruu_for_extremes"] == "pi^2/16 for plateau")
    check(results["returns"]["first"] == 6 and results["short"]["first"] is None)
    check(results["irrational"]["search"][0]["common"] == ["-1", "-1", "1"])
    check(results["refined"]["count"] == 2 and results["quartet"]["count"] == 4)
    check(results["conflict"]["count"] == 0)
    check(results["repeat"]["search"][0]["traces"] == [["0", "0"]])
    check(results["mixed"]["search"][0]["traces"] == [["-1", "-1"], ["1", "1"]])
    check(results["single"]["search"][0]["traces"] == [["-1", "-1"]])
    return audit(results)


def run(folder, lean=False):
    from .pulses_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "pulses.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "beams.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = pulses_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=pulses_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
