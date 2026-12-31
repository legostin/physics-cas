"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, rescale_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .rescale_audit import audit
from .rescale_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "jump",
    "tie",
    "flat",
    "strict",
    "leading",
    "first",
    "reverse",
    "control",
    "forces",
    "subset",
    "single",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    result = results["demo"]["result"]
    (fam,) = result["families"]
    check(fam["point"] == list(map(str, [-8, -2, -2, 0, 3, -3, 3, -3])))
    check(fam["offsets"] == {"mismatch": "-6", "dx2": "-6", "ux": "-3"})
    check(fam["readings"]["potential"]["at"] == "42")
    check(results["demo"]["stability"]["radius"] == "1437683238/9129786775")
    check(results["flat"]["stability"]["radius"] == "1/3")
    check(results["flat"]["result"]["families"][0]["offsets"] == {"H": "6"})
    check(results["leading"]["result"]["families"][0]["free"] == ["dx", "dy"])
    check(len(results["tie"]["result"]["families"]) == 2)
    check(results["forces"]["stability"]["status"] == "forced")
    for k in ("jump", "control"):
        z = results[k]
        check(Q(z["row"]["energy"][0]) > 0 and z["gauge_squared_factor"] == 15625)
        check(Q(z["drop"][0]) > 54)
    check(Q(results["jump"]["normalized"][1]) < -43)
    check(Q(results["control"]["normalized"][0]) > 14)
    return audit(results)


def run(folder, lean=False):
    from .rescale_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "rescale.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "trial.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = rescale_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=rescale_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
