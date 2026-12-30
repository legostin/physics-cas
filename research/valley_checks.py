"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, valley_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .valley_audit import audit
from .valley_inputs import FLOW, cases, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "index",
    "cover",
    "free",
    "signed",
    "long",
    "denom",
    "edge",
    "none",
    "all",
    "single",
    "duala",
    "dualb",
    "square",
    "double",
    "gap",
    "even",
    "shallow",
    "test",
    "off",
    "blind",
    "blindtwo",
    "slow",
    "small",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    check(results["all"]["counts"] == {"4": 48, "6": 16})
    for name in ("test", "index", "signed"):
        check(results[name]["probe"]["total"] == "0")
    check(results["gap"]["probe"]["total"] == "2/5")
    check(Q(results["off"]["probe"]["total"]) > 0)
    for key, order, zero in (
        ("single", 4, 2),
        ("duala", 4, 2),
        ("dualb", 4, 2),
        ("square", 6, 2),
        ("double", 6, 2),
        ("blind", None, 3),
        ("blindtwo", None, 4),
    ):
        (data,) = results[key]["forms"]
        check(data["classification"]["degree"] == order and data["well"]["zero"] == zero)
    check(results["duala"]["forms"] == results["dualb"]["forms"])
    check(results["duala"]["samples"] != results["dualb"]["samples"])

    def drift(k):
        return Q(results[k]["forms"][0]["well"]["curve"]["leading"])

    check(drift("single") == 10**4 * drift("slow"))
    return audit(results)


def run(folder, lean=False):
    from .valley_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "valley.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "valley.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = valley_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=valley_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
