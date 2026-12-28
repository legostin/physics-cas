"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from pathlib import Path

from physics_cas import lab, torus, torus_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.torus_masks import check

from .torus_audit import audit
from .torus_inputs import FLOW, controls, exports, inputs, load, recipe, update

PROOFS = [
    "demo",
    "common",
    "eight",
    "odd",
    "coprime",
    "shared",
    "first",
    "none",
    "scan0",
    "scan1",
    "flip0",
    "flip1",
    "soft0",
    "soft1",
    "final0",
    "final1",
    "four",
    "short",
    "loose",
    "over",
    "heavy",
    "base",
]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and list(models) == PROOFS)
    check(models.keys() == {k for k, r in results.items() if r["format"] == torus.FORMAT})
    check(all(t == load(k) for k, t in models.items()))
    check(all(results[k]["status"] == s for k, (_, s) in controls().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in update().items()))
    for k, (u, spec) in exports().items():
        r = results[k]
        check(r["input"] == spec | {"source": results[u]["input"]})
        check(r["status"] == "embedded")
        check(all(d["count"] == 1 for d in r["products"]["masks"].values()))
        d = r["kinetic"]
        check(d["total"] == d["minimum"] == 15)
        check(d["extra"]["power"]["order"] == 3 and d["active_power"]["order"] == 4)
    check(results["shared"]["kinetic"]["total"] == 16)
    check(results["eight"]["products"]["integer"]["kind"] == "conjugate")
    check(results["odd"]["products"]["integer"]["kind"] == "odd")
    check(results["coprime"]["products"]["integer"]["kind"] == "coprime")
    data = audit({k: results[k] for k in models})
    s = data["through_24"]
    check(s["all"] == 491 and s["degree_at_least_four"] == 243)
    check(s["outcomes"] == {"both": 98, "conjugate": 96, "odd": 41, "one": 8})
    check(len(s["five_extra_both"]) == 6 and s["five_extra"] == 8)
    check(data["through_40"]["kinds"] == {"half": 591, "conjugate": 489, "odd": 237, "coprime": 24})
    return data


def run(folder, lean=False):
    from .torus_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "torus.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "radii.svg", figure(results, metadata))
    for k in PROOFS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
        p = torus_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=torus_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
