"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from pathlib import Path

from physics_cas import edges_lean, lab, workflow
from physics_cas.edges import check
from physics_cas.edges_check import verify as inspect
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .edges_inputs import FLOW, cases, inputs, load, recipe, updates
from .edges_numerics import checks

PROOFS = list(inputs())


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    for record in results.values():
        inspect(record)
    r = results["demo"]
    check((r["first_possible"], r["first_guaranteed"], r["recommended"]) == (4, 22, "p"))
    check(results["refined"]["first_guaranteed"] == 16)
    check(results["strict"]["first_guaranteed"] == 7)
    check(results["exact"]["first_guaranteed"] == 6)
    check(results["fit"]["first_integer_bounds"] == [3, 3])
    check(results["cap"]["first_integer_bounds"] == [33, 60])
    check(results["under"]["critical_interval"] == results["over"]["critical_interval"])
    c = checks()
    check(results["over"]["critical_interval"] == c["critical"][0]["critical_bracket"])
    return c


def run(folder, lean=False):
    from .edges_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "edges.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "threshold.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = edges_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=edges_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
