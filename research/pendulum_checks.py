"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, pendulum, pendulum_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .pendulum_audit import audit
from .pendulum_inputs import (
    FLOW,
    MATCH,
    NAMES,
    ROOT,
    SPLIT,
    exports,
    inputs,
    load,
    recipe,
    updates,
)

PROOFS = [
    "demo",
    "earlysingle",
    "earlydualA",
    "earlydualB",
    "earlysquare",
    "earlydouble",
    "allsingle",
    "alldualA",
    "alldualB",
    "allsquare",
    "alldouble",
    "noMatter",
    "linear",
    "large",
    "tight",
    "flat",
]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and list(models) == PROOFS[:-1] + ["away", "flat"])
    check(models.keys() == {k for k, t in results.items() if t["format"] == pendulum.FORMAT})
    check(all(load(k) == v for k, v in models.items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    prior = json.loads((ROOT / "reports/exposure/zero.json").read_text())
    check(
        [row["id"] for row in prior["rows"] if row["status"] == "open"]
        == [results["all" + k]["input"]["pick"] for k in NAMES]
    )
    check(results["demo"]["orbit"] == results["allsquare"]["orbit"])
    for k in SPLIT:
        z = results[k]
        check(z["input"]["source"] == results["heavy"]["input"])
        check(z["probe"]["status"] == ("possible" if k in MATCH else "miss"))
        o = z["orbit"]
        check(Q(o["energy"]) <= Q(o["phase_energy"]) <= Q(o["budget"]))
        check(Q(o["total_error"]) < Q("0.234"))
        check(all(item["status"] == "possible" for item in z["channels"].values()))
    check(results["noMatter"]["calibration"]["forces"]["matter"] == "0")
    check(results["linear"]["by"] == results["tight"]["by"] == "padding")
    check(results["away"]["by"] == "scale" and results["large"]["by"] == "energy")
    check(results["flat"]["probe"]["status"] == "miss")
    return audit(results)


def run(folder, lean=False):
    from .pendulum_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "pendulum.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "plot.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = pendulum_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=pendulum_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
