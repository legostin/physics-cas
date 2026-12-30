"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import deform_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .deform_audit import audit
from .deform_inputs import FLOW, cases, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "six",
    "mixed",
    "trace",
    "table",
    "limit",
    "edge",
    "small",
    "measure5",
    "measure6",
    "volume",
    "resolution",
    "order4",
    "order5",
    "order6",
    "varying",
    "coarse",
    "local",
    "blind",
    "exchange",
    "shallow",
    "wrong",
    "tighter",
    "joint",
    "large",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    check(all(results[k]["status"] == s for k, (_, s) in cases().items()))
    for name, steps in (("order5", [967, 4, 2, 2, 1]), ("order6", [2137, 12, 2, 2, 2, 1])):
        check([t["remaining"] for t in results[name]["history"]] == steps)
    check(results["order4"]["inside"] == 2)
    check(results["coarse"]["count"] == 5 and results["coarse"]["inside"] == 3)
    check(results["shallow"]["count"] == 1 and results["shallow"]["inside"] == 0)
    check(results["local"]["odd_ring"]["sign"] == -1)
    check(results["mixed"]["degree"] == 4)
    for k in ("lower", "upper"):
        check(abs(Q(results["resolution"][k]) / Q(results["tighter"][k]) - 10) < Q(1, 10**18))
    return audit(results)


def run(folder, lean=False):
    from .deform_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "deform.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "deform.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = deform_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=deform_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
