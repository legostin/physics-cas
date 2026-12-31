"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, ratio_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .ratio_audit import audit
from .ratio_inputs import FLOW, cases, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "pair",
    "two",
    "triple",
    "fine",
    "tilted",
    "shift",
    "limited",
    "below",
    "above",
    "blank",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in updates().items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    demo = results["demo"]
    check(len(demo["trace"]) == 10 and demo["lower"]["factor"] == "104")
    check(
        demo["lower"]["tree"]
        == {
            "ray": [0, 2, 4, 1],
            "left": {"weight": "0"},
            "right": {"ray": [1, 2, 1, 1], "left": {"weight": "0"}, "right": {"weight": "2/3"}},
        }
    )
    check(
        demo["lower"]["path"]["vertex"] == [4, 0, 1] and demo["lower"]["path"]["energy"] == "3/28"
    )
    for key, n in (("pair", 2), ("two", 2), ("triple", 3), ("shift", 3)):
        check(Q(results[key]["lower"]["factor"]) == n)
    check(results["two"]["lower"]["tree"] == {"weight": "1/2"})
    check(results["triple"]["lower"]["work"]["retries"] > 0)
    for key, square in (("fine", 8), ("tilted", 152)):
        r = results[key]
        check(Q(r["lower"]["factor"]) ** 2 < square < Q(r["upper"]["ratio"]) ** 2)
    check(max(results["tilted"]["lower"]["tree"]["ray"]) > 10**6)
    check(
        results["limited"]["lower"]["factor"] == "1037/10"
        and results["limited"]["upper"]["ratio"] == "522/5"
    )
    check(results["blank"]["lower"] is results["blank"]["upper"] is None)
    check(results["above"]["upper"]["at"] == [3, 0, 1, "5/57"])
    return audit(results)


def run(folder, lean=False):
    from .ratio_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "ratio.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "cones.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = ratio_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=ratio_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
