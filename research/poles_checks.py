"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, poles_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .poles_audit import audit
from .poles_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "tower",
    "loose",
    "cutoff",
    "zero",
    "point",
    "bulk",
    "theta",
    "weighted",
    "narrow",
    "broad",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    for k, want in {
        "demo": [100],
        "loose": [80],
        "tower": [102, 82],
        "zero": [2645, 1396],
        "point": [84, 69],
        "theta": [98, 78],
        "weighted": [96, 76],
        "narrow": [99, 79],
        "broad": [115, 91],
    }.items():
        check([r["search"][0]["first_ev"] for r in results[k]["rows"]] == [e * 10**6 for e in want])
    t = results["weighted"]
    check(t["origin"]["mask"] == [0, 1, 2, 3, 4, 6, 7, 8, 9])
    check(len(t["origin"]["skip"]) == 1 and len(t["origin"]["cases"]) == 4)
    for i, r in enumerate(t["rows"]):
        check(r["wrapped"] == 9 and r["dimension"] == 19 + i and r["transverse"] == 10 + i)
        check(r["continuous"]["energy_ev"] == [77, 62][i] * 10**6)
        check(Q(r["delta"]) < Q("2.05e-7"))
        check(r["search"][2]["first_ev"] == [133, 104][i] * 10**6)
        for old, now in zip(results["theta"]["rows"][i]["tests"], r["tests"], strict=True):
            check(Q(old["average"]) <= Q(now["average"]))
        check(all(y["status"] == "open" for y in results["bulk"]["rows"][i]["search"]))
        v = results["cutoff"]["rows"][i]
        check(v["status"] == "open" and v["continuous"]["energy_ev"] == 60 * 10**6)
        check(Q(v["continuous"]["upper"]) < Q(["0.00446", "0.387"][i]))
    return audit(results)


def run(folder, lean=False):
    from .poles_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "poles.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "bands.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = poles_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=poles_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
