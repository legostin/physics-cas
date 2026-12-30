"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import barrier_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .barrier_audit import audit
from .barrier_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "unit",
    "demo",
    "curve",
    "fixed",
    "reverse",
    "bulk",
    "boundary",
    "percent",
    "joint",
    "left",
    "right",
    "refined",
    "test",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    equal = results["demo"]
    check(equal["fold"] == results["refined"]["fold"])
    check(Q("0.98473") < Q(equal["fold"]["threshold"]) < Q("0.98474"))
    check(results["unit"]["response"] == results["joint"]["response"])
    check(Q(results["unit"]["response"]["mixed"]) > 0 > Q(results["reverse"]["response"]["mixed"]))
    check(all(Q(results[k]["response"]["mixed"]) == 0 for k in ("bulk", "boundary")))
    check(all(Q(results[k]["fold"]["threshold"]) == 1 for k in ("left", "right")))
    check(Q(equal["fold"]["threshold"]) < Q(results["fixed"]["threshold"]) < 1)
    scan = results["curve"]
    check(scan["candidate"]["threshold"] == results["test"]["fold"]["threshold"])
    check(Q("0.5137") < Q(scan["candidate"]["share"]) < Q("0.5138"))
    check(Q(scan["candidate"]["threshold"]) < Q(equal["fold"]["threshold"]))
    check(all(Q(t["bend"]) > 0 for t in scan["curve"]))
    return audit(results)


def run(folder, lean=False):
    from .barrier_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "barrier.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "barrier.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = barrier_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=barrier_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
