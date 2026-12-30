"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, sumrule_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .sumrule_audit import audit
from .sumrule_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "joint",
    "axis",
    "one",
    "single",
    "light",
    "stiff",
    "higher",
    "far",
    "loss",
    "silent",
    "allow",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    for i, r in enumerate(results["joint"]["rows"]):
        check(r["dimension"] == 19 + i and r["axes"] == 9 and r["wrapped"] == 9)
        a = r["windows"][4]
        check(a["edge_ev"] == 2000000 and a["degree"] == 3)
        check([x["partners"] for x in a["charges"]] == [40, 40, 40, 35, 25, 10])
        check(Q(a["isolated"]["direct_min"]) > Q("17.953"))
        check([t["degree"] for t in a["magnetic"]["bands"]] == [1, 2])
        check(Q(a["magnetic"]["lower"]) > Q("1.8335e-7"))
        check(Q(r["windows"][1]["magnetic"]["lower"]) > Q("1.509e-11"))
        check(Q(r["windows"][-1]["magnetic"]["lower"]) > Q("1.0934e-5"))
        for k, lo, hi in (
            ("axis", "9.64e-9", "9.65e-9"),
            ("one", "8.67e-8", "8.68e-8"),
            ("single", "1.449e-7", "1.45e-7"),
            ("loss", "1.83e-11", "1.84e-11"),
            ("higher", "8.96e-8", "8.97e-8"),
        ):
            check(Q(lo) < Q(results[k]["rows"][i]["windows"][0]["magnetic"]["lower"]) < Q(hi))
        for k in ("stiff", "far", "light"):
            row = results[k]["rows"][i]
            window = row["windows"][0]
            check(Q(row["uniform_first_sq_ev"]) * 4 > window["edge_ev"] ** 2)
            check(window["charges"][0]["partners"] == 0)
        check(results["higher"]["rows"][i]["windows"][0]["charges"][3]["partners"] == 32)
        check(results["silent"]["rows"][i]["windows"][0]["charges"][3]["partners"] == 35)
    return audit(results)


def run(folder, lean=False):
    from .sumrule_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "sumrule.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "charge.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = sumrule_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=sumrule_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
