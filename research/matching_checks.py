"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, matching_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .matching_audit import audit
from .matching_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "tile",
    "exact",
    "positive",
    "more",
    "less",
    "mirror",
    "far",
    "back",
    "drift",
    "previous",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    for k, count in (("demo", 4), ("positive", 4), ("exact", 4), ("more", 2), ("less", 0)):
        u = results[k]
        check(len(u["solutions"]) == count)
        check(u["distinct_masses"] == (count > 1))
        check(all(row["excludes_odd_x"] for row in u["solutions"]))
    check([p["nearest_odd"] for p in results["demo"]["solutions"]] == [43, 85, -43, -85])
    for k in ("tile", "back"):
        top = results[k]["sectors"][1]
        check(max(abs(Q(v)) for v in top["gauge_ppm"]) < 500)
        check(0 < Q(top["energy"][0]) < Q(top["energy"][1]) < 1)
    check(Q(results["drift"]["sectors"][1]["energy"][1]) < Q("0.075"))
    return audit(results)


def run(folder, lean=False):
    from .matching_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "matching.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "branches.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = matching_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=matching_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
