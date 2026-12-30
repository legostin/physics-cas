"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from pathlib import Path

from physics_cas import hessian_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .hessian_audit import audit
from .hessian_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "rankplusscan0",
    "rankminusscan0",
    "rankplusscan1",
    "rankminusscan1",
    "rankplusflip0",
    "rankminusflip0",
    "rankplusflip1",
    "rankminusflip1",
    "masssingle",
    "massdualA",
    "massdualB",
    "masssquare",
    "massdouble",
    "common",
    "apart",
    "opposite",
    "independent",
    "quiet",
    "below",
    "above",
    "small",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(results["demo"]["status"] == "fixed")
    check(all(results[k]["rows"][0]["label"] == "free" for k in ("apart", "opposite")))
    check(results["common"]["rows"] == [results["apart"]["rows"][0] | {"label": "fixed"}])
    return audit(results)


def run(folder, lean=False):
    from .hessian_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "hessian.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "axes.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = hessian_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=hessian_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
