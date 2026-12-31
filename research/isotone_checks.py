"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import isotone_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .isotone_audit import audit
from .isotone_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "pairs",
    "numbers",
    "fixed",
    "positive",
    "robust",
    "wide",
    "repeat",
    "overlap",
    "three",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    z = results["demo"]
    check(len(z["pair_cover"]) == 4 and z["minimum_cover"])
    check(
        z["joint"] == results["fixed"]["joint"]
        and z["fixed_inputs"] == results["fixed"]["fixed_inputs"]
    )
    check(Q("20.1856") < Q(z["joint"][0]) * 10**6 < Q(z["joint"][1]) * 10**6 < Q("20.1857"))
    check(Q(results["robust"]["joint"][0]) * 10**6 > 746)
    check(Q(results["wide"]["joint"][0]) * 10**6 > 3325)
    check(not z["union"]["attained"] and results["wide"]["intersection"]["attained"])
    check(results["repeat"]["joint"] == ["0", "0"] and not results["repeat"]["union"]["attained"])
    check(results["numbers"]["joint"] == ["1/13", "1/13"])
    return audit(results)


def run(folder, lean=False):
    from .isotone_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "isotone.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "directions.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = isotone_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=isotone_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
