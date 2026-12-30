"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, twins_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .twins_audit import audit
from .twins_inputs import FLOW, cases, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "three",
    "five",
    "seven",
    "nine",
    "eleven",
    "thirteen",
    "fifteen",
    "late",
    "early",
    "reverse",
    "alone",
    "unfiltered",
    "scan1",
    "flip0",
    "flip1",
    "fewer",
    "slow",
    "loose",
    "short",
    "large",
    "first",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    for k in ("demo", "scan1", "flip0", "flip1"):
        c = results[k]["catalogue"]
        check(len(c["samples"]) == 64 and c["classes"] == 62 and len(c["twins"]) == 2)
        check(all(t["degree"] == 6 for t in c["twins"]))
    for k in ("three", "five", "seven", "nine", "eleven", "thirteen", "fifteen"):
        q = results[k]["law"]
        check(q["sign"] == (-1) ** ((q["m"] - 1) // 2))
    check(Q(results["late"]["motion"]["signal_max"]) < Q("3.28e-11"))
    check(Q(results["short"]["motion"]["signal_max"]) < Q("5.01e-13"))
    check(results["alone"]["motion"]["by"] == "partner")
    return audit(results)


def run(folder, lean=False):
    from .twins_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "twins.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "twins.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = twins_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=twins_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
