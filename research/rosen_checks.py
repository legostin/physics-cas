"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, rosen_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .rosen_audit import audit
from .rosen_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = list(inputs())


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    demo = results["demo"]
    m = demo["model"]
    check(m["count"] == 3 and m["maximum"] == "27/256" and m["first_impossible"] == "-11/16")
    check(m["mean"] == "5/128" and m["factor"] == ["3/16", "1/2", "1"])
    check([r["mean"] for r in demo["signals"]] == ["123/128", "27/32", "83/128"])
    s = demo["sensor"]
    check(
        s["status"] == "separated"
        and s["precision_met"]
        and s["crossing"]["bracket"] == ["1/8", "3/16"]
    )
    check(Q("3/10") < Q(s["lower"]) <= Q(s["upper"]) < Q("38/125"))
    check(results["noisy"]["sensor"]["status"] == "overlap")
    check(results["one"]["model"]["at_zero"] and results["edge"]["model"]["at_zero"])
    check(results["many"]["model"]["count"] == 4)
    check(results["cross"]["sensor"]["crossing"]["order"] == [2, 0, 1])
    check(results["duplicate"]["sensor"]["upper"] == "0")
    check(not results["stopped"]["sensor"]["precision_met"])
    check(results["finished"]["sensor"]["lower"] == results["finished"]["sensor"]["upper"] == "1/4")
    return audit(results)


def run(folder, lean=False):
    from .rosen_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "rosen.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "signals.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = rosen_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=rosen_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
