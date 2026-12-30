"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import facet_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .facet_audit import audit
from .facet_inputs import FLOW, cases, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "simple",
    "blind",
    "same",
    "pair",
    "narrow",
    "nineteen",
    "twenty",
    "weak",
    "distinct",
    "three",
    "many",
    "tiny",
    "standard",
    "resolve",
    "window",
    "through",
    "plus3",
    "plus4",
    "close",
    "deeper",
    "other",
    "huge",
    "shuffle",
    "uniformtail",
    "invent",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    check(results["simple"]["path"]["squares"] == ["1", "2", "2", "1/4"])
    check(results["simple"]["path"]["velocity"] == ["-1", "-1", "-1", "3"])
    check(results["demo"]["hidden"] and results["invent"]["hidden"])
    check(
        results["demo"]["critical"] == results["huge"]["critical"] == results["shuffle"]["critical"]
    )
    check(results["nineteen"]["radial"] == "escape" and results["twenty"]["radial"] == "rise")
    check(results["unsettled"]["status"] == "open" and results["resolve"]["status"] == "confined")
    check(results["through"]["path"]["form"] == "through")
    check(
        Q(results["uniformtail"]["face"]["uniform"])
        < 1
        < Q(results["uniformtail"]["face"]["weighted"])
    )
    y = results["window"]
    check(Q("1.035920") < Q(y["critical"][0]) < Q(y["critical"][1]) < Q("1.035921"))
    for name, a, b in (("lower", "1.06219", "1.0622"), ("upper", "4.2863", "4.2869")):
        l, h = (Q(t["q"]) for t in y["crossings"][name])
        check(Q(a) < l < h < Q(b))
    return audit(results)


def run(folder, lean=False):
    from .facet_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "facet.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "facet.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = facet_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=facet_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
