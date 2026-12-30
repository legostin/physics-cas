"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, polygon_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .polygon_audit import audit
from .polygon_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "polyscan0",
    "polyscan1",
    "polyflip0",
    "polyflip1",
    "alone",
    "reverse",
    "boundary",
    "fraction",
    "uncertain",
    "broad",
    "pair",
    "missed",
    "partial",
    "three",
    "seven",
    "nine",
    "composite",
    "outside",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    z = results["demo"]
    check(z["status"] == "mixed" and z["response"]["lower"] == "775/192")
    for k, t in exports().items():
        r = results[k]
        sign = -1 if r["geometry"]["swap"] else 1
        check(r["chi_sign"] == sign)
        check(r["response"] == z["response"])
        parent = results[t[0]]
        check(r["input"]["source"] == parent["input"])
        check([v["mask"] for v in r["masks"]] == [v["mask"] for v in parent["sectors"]])
        check(r["algebra"]["applies"] and all(v["rotation"] == 5 for v in r["masks"]))
        check([v["rank"] for v in parent["spaces"]] == r["algebra"]["ranks"][1:9])
    check(z["root"]["limit"] == "1/362880")
    a, b = map(Q, z["root"]["gap"])
    check(Q("2.755731920e-6") < a < b < Q("2.755731924e-6"))
    for k, p, q in (("pair", "25/16", "5/16"), ("missed", "0", "-5/16")):
        t = results[k]["masks"][0]
        check(t["mixed_power"][0] == p and t["mixed_product"][0] == q)
    check(results["partial"]["masks"][0]["rotation"] == 5)
    check(results["nine"]["masks"][0]["rotation"] == 3)
    check(not results["partial"]["algebra"]["applies"])
    check(results["alone"]["chi_sign"] == 0)
    check(results["fraction"]["chi_sign"] == -1)
    check(results["boundary"]["response"]["power"] == 10)
    check(results["uncertain"]["chi_sign"] is None and results["outside"]["geometry"] is None)
    c = results["composite"]["masks"][0]
    check(any(map(Q, c["mixed_power"])) and not any(map(Q, c["mixed_product"])))
    return audit(results)


def run(folder, lean=False):
    from .polygon_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "polygon.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "protection.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = polygon_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=polygon_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
