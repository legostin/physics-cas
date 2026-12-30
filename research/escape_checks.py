"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import escape_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .escape_audit import audit
from .escape_inputs import FLOW, cases, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "nineteen",
    "small",
    "long",
    "high",
    "axis",
    "group",
    "balanced",
    "corners",
    "twoform",
    "highest",
    "family",
    "critical",
    "bare",
    "short",
    "strong",
    "weak",
    "near",
    "deep",
    "resolve",
    "linked",
    "reweighted",
    "insufficient",
    "asymmetric",
    "boundary",
    "raised",
    "enough",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    check(results["critical"]["outcome"] == {"escape": 16, "minimum": 48})
    check(results["bare"]["outcome"] == {"escape": 64})
    check(results["nineteen"]["ray"]["shrinking"] == 15)
    check(results["axis"]["ray"]["shrinking"] == 2)
    check(results["group"]["rate"] == "0")
    check(results["corners"]["rate"] == "1269/166")
    check(results["reweighted"]["rate"] == "2123/222")
    for key, num in (("demo", "2.009961"), ("nineteen", "2.013614")):
        a, b = map(Q, results[key]["critical"])
        check(a <= b < Q(num))
    check(
        Q(results["deep"]["critical"][1])
        < Q(results["near"]["price"])
        < Q(results["near"]["critical"][1])
    )
    return audit(results)


def run(folder, lean=False):
    from .escape_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "escape.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "escape.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = escape_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=escape_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
