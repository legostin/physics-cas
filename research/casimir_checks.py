"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import casimir, casimir_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .casimir_audit import audit
from .casimir_inputs import FLOW, controls, exports, inputs, load, recipe, updates
from .casimir_momentum import certificate

PROOFS = [
    "demoLoop",
    "twoRings",
    "late",
    "allscan0",
    "allscan1",
    "allflip0",
    "allflip1",
    "allsoft0",
    "allsoft1",
    "allfinal0",
    "allfinal1",
    "tenMore",
    "pointBase",
    "pointHigh",
    "gravity",
    "negative",
    "fixed",
    "cancel",
    "coarse",
    "lowerBase",
    "upperBase",
    "lowerHigh",
    "upperHigh",
]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and list(models) == PROOFS)
    check(models.keys() == {k for k, v in results.items() if v["format"] == casimir.FORMAT})
    check(all(load(k) == m for k, m in models.items()))
    check(all(results[k]["status"] == s for k, (_, s) in controls().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    for k, (u, d, _) in exports().items():
        z = results[k]
        check(z["input"] == d | {"source": results[u]["input"]})
        if not k.startswith("all"):
            continue
        p = z["stationary"]
        check(p["complete"] and Q(p["error"]) < 350 and Q(p["leading"]) > 543)
        check(Q(p["upper"]) < Q("0.01604"))
        check(
            {k: t["verdict"] for k, t in z["branches"].items()}
            == {"pp": "maximum", "pm": "saddle", "mp": "saddle", "mm": "clock"}
        )
        check(Q(z["branches"]["pp"]["comparison"]["upper"]) < Q("0.001754"))
    check(not results["coarse"]["stationary"]["complete"])
    check(results["fixed"]["branches"]["fixed"] == results["allscan0"]["branches"]["pp"])
    check(Q(results["gravity"]["stationary"]["upper"]) < Q("0.00457"))
    check(
        results["demoLoop"]["branches"]["fixed"]["loop"]
        == results["fixed"]["branches"]["fixed"]["loop"]
    )
    return audit(results)


def run(folder, lean=False):
    from .casimir_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "casimir.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "phases.svg", figure(results, metadata))
    proof = certificate(metadata["momentum"])
    lab.write_file(folder / "momentum.lean", proof)
    if lean:
        print("momentum", verify(proof, theorem=THEOREM), flush=True)
    for k in PROOFS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
        p = casimir_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=casimir_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
