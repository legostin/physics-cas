"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import drift_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .drift_audit import audit
from .drift_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "allFive",
    "unresolved",
    "box",
    "few",
    "calibrated",
    "large",
    "without",
    "centers",
]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and models.keys() <= results.keys())
    check(all(t == load(k) for k, t in models.items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(results["demo"]["necessary_open_interval"] == ["1", "3"])
    base = results["allFive"]
    check(base["necessary_open_interval"] == ["1/100", "3/100"])
    check(results["calibrated"]["necessary_open_interval"] == ["1/1000", "2/25"])
    z = base["reduction"]
    check(len(z["cases"]) == 5 and len(base["points"]) == 95)
    check([t["frequency"] for t in z["cases"]] == [4, 8, 8, 8, 16])
    check(z["endpoints"] == [3, 5, 10] and Q(z["curvature"]) > Q("0.01362"))
    check(Q(z["high"]["amplitude"]) < Q("3.805") and Q(z["short"]["amplitude"]) < Q("0.146"))
    check([t["amplitude"] for t in z["bands"]] == [62, 65])
    check([Q(t["residual"]) for t in z["bands"]] == [Q("0.003"), Q("0.0016")])
    for k, n in (
        ("allFive", [63, 154, 156, 267]),
        ("calibrated", [46, 0, 148, 0]),
        ("few", [2] * 4),
    ):
        check([len(c["cells"]) for t in results[k]["tests"] for c in t["cuts"]] == n)
    for k, v in (
        ("without", "dynamics"),
        ("large", "contrast"),
        ("centers", "contrast"),
        ("few", "frequency"),
    ):
        check(results[k]["by"] == v and "necessary_open_interval" not in results[k])
    return audit(results)


def run(folder, lean=False):
    from .drift_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "drift.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "trend.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = drift_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=drift_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
