"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import dilation_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .dilation_audit import audit
from .dilation_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = ["demo", "simple", "origin", "bulk", "wall", "both", "inside", "middle", "small"]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    r = results["demo"]
    check(r["candidates"] == 7 and len(r["lines"]) == 3)
    (unique,) = [v for v in r["lines"] if v["ratio_floor"] is not None]
    check(unique["direction"] == [0, 1, -2] and unique["ratio_floor"] == "3/8")
    check(unique["residues"][-4:] == ["3", "8", "48", "280/9"])
    check(results["simple"]["lines"][0]["ratio_floor"] == "1/3")
    check(results["small"]["row"]["flux"] == [-101, 1, 64466])
    check(Q(results["small"]["row"]["ppm"][1]) < Q(7, 100))
    check(
        all(
            Q(results[k]["observables"]["ratio"][0]) > Q(999, 1000)
            for k in ("origin", "middle", "small")
        )
    )
    return audit(results)


def run(folder, lean=False):
    from .dilation_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "dilation.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "scales.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = dilation_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=dilation_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
