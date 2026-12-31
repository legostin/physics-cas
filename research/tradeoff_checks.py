"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, tradeoff_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .tradeoff_audit import audit
from .tradeoff_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "contrast",
    "purity",
    "source",
    "trio",
    "ellipse",
    "low",
    "corners",
    "stopped",
    "weight",
    "null",
    "blank",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    demo = results["demo"]
    win = demo["winner"]
    check(
        win["weights"] == [0, 0, 1] and win["curve"] == [["1", "-53", "240"], ["3", "-16", "-60"]]
    )
    check(win["monotonicity"]["status"] == "nonincreasing")
    check([o["coefficient"] for o in demo["penalty"]["trace"]] == [2, 4, 8, 16, 12, 10, 11])
    check(demo["penalty"]["accepted"]["coefficient"] == 12)
    check(demo["penalty"]["rejected"]["report"]["at"] == [3, 0, 1, "109/1232"])
    check(results["trio"]["winner"]["weights"] == [1, 1, 1])
    check(results["trio"]["trace"][-1]["degree"] == 3)
    check(results["weight"]["winner"]["weights"] == [1, 9])
    check(results["purity"]["winner"]["monotonicity"]["status"] == "nonmonotone")
    check(results["source"]["winner"]["monotonicity"]["status"] == "nondecreasing")
    check(Q(results["null"]["denominator"]["value"]) == 0)
    check(results["low"]["winner"]["monotonicity"]["status"] == "constant")
    check(len(results["corners"]["trace"]) == 2 and not results["blank"]["trace"])
    return audit(results)


def run(folder, lean=False):
    from .tradeoff_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "tradeoff.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "window.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = tradeoff_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=tradeoff_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
