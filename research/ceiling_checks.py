"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import ceiling_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .ceiling_audit import audit
from .ceiling_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "matter",
    "pair",
    "edge",
    "outside",
    "integer",
    "short",
    "small",
    "flat",
    "zero",
    "triple",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    check(results["demo"]["work"]["nodes"] == 5)
    check(results["demo"]["tree"]["ray"] == [0, 2, 9, 5])
    check(results["edge"]["work"]["nodes"] == 9)
    check(results["outside"]["point"] == [13, 0, 7, 0])
    check(Q(results["outside"]["value"]) == Q(-1972111491, 2117900516))
    check(results["integer"]["point"] == [2, 0, 1, 0])
    check(results["small"]["work"]["nodes"] == 7)
    check(Q(results["zero"]["value"]) == 0)
    check(results["triple"]["point"] == [1, 1, 1] and Q(results["triple"]["value"]) == Q(-3, 10))
    check(
        (FLOW.parents[2] / "PhysicsCAS/CeilingCone.lean").read_text()
        == ceiling_lean.source(results["demo"], library=True)
    )
    return audit(results)


def run(folder, lean=False):
    from .ceiling_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "ceiling.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "limit.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = ceiling_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=ceiling_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
