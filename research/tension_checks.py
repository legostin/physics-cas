"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, tension_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .tension_audit import audit
from .tension_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "maskscan0",
    "maskscan1",
    "maskflip0",
    "maskflip1",
    "extra",
    "six",
    "freedom",
    "same",
    "seven",
    "fourth",
    "earlytest",
    "coarse",
    "rough",
    "tiny",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    r = results["demo"]
    w = r["search"]["witness"]
    check([s["dimension"] for s in r["sectors"]] == [6, 9])
    check([q["waves"] for q in w["rows"]] == [[[2, 2], [4, 4]], [[2, -3], [6, 1]]])
    a, b = map(Q, w["det"])
    check(Q("-492441695.1") < a < b < Q("-492429394.5"))
    for k in ("demo", "maskflip0", "maskflip1", "extra", "earlytest", "tiny"):
        h = results[k]["search"]["witness"]
        check(h["order"] == 8 and Q("15.32") < Q(h["lower"]) < Q("15.33"))
    for k, c, m in (
        ("six", "2.514", 5),
        ("maskscan0", "26.19", 5),
        ("maskscan1", "26.19", 5),
        ("same", "3.4759", 7),
        ("freedom", "77.495", 7),
    ):
        v = results[k]["search"]["witness"]
        check(v["order"] == m and Q(c) < Q(v["lower"]) < Q(c) + Q(".001"))
    check([t["rank"] for t in results["earlytest"]["spaces"]] == [0, 0, 0, 1, 1, 1, 2, 2, 3, 4])
    check(r["spaces"][4]["basis"] == [["1", "10", "5"]])
    check(r["spaces"][6]["basis"] == [["1", "0", "1", "2/7"], ["0", "1", "2/5", "-1/35"]])
    check(all(Q(t[0]) > 0 for t in w["rows"][1]["delta"]))
    for k in ("seven", "fourth", "coarse", "rough"):
        check(results[k]["search"]["witness"] is None)
    return audit(results)


def run(folder, lean=False):
    from .tension_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "tension.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "residue.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = tension_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=tension_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
