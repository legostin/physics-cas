"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, opacity_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .opacity_audit import audit
from .opacity_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "allplusscan0",
    "allminusscan0",
    "allplusscan1",
    "allminusscan1",
    "allplusflip0",
    "allminusflip0",
    "allplusflip1",
    "allminusflip1",
    "plain",
    "center",
    "static",
    "noshift",
    "gain",
    "early",
    "near",
    "normal",
    "rigid",
    "precise",
    "few",
    "lighter",
    "half",
    "anchor",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    for k in exports():
        z = results[k]
        check(z["mask"] and z["axes"] == z["wrapped"] == len(z["mask"]))
        check([r["dimension"] for r in z["rows"]] == [15, 18, 19, 20])
        check([r["cases"] for r in z["rows"]] == [4, 4, 8, 48])
        expected = "0.799926" if z["axes"] == 6 else "0.739971"
        check(max(Q(r["search"]["fraction"]) for r in z["rows"]) == Q(expected))
        check(all(r["flat"] is None and r["status"] == "excess" for r in z["rows"]))

    def one(k):
        return results[k]["rows"][0]

    for k, x in [
        ("demo", "0.799926"),
        ("plain", "0.830782"),
        ("center", "0.828115"),
        ("noshift", "0.800161"),
        ("precise", "0.749624"),
        ("anchor", "0.301282"),
        ("gain", "0.925289"),
    ]:
        check(Q(one(k)["search"]["fraction"]) == Q(x))
    check(len(one("demo")["search"]["pieces"]) == 7)
    check(not one("few")["search"]["pieces"])
    check(one("demo")["search"]["single"] == one("static")["search"]["fraction"])
    for k, lo, hi in [
        ("normal", "0.5496", "0.5497"),
        ("rigid", "1.0992", "1.0993"),
        ("near", "0.71288", "0.71289"),
        ("early", "1.0082", "1.0083"),
    ]:
        v = one(k)["flat"]
        a, b = map(Q, v["crossing"])
        check(Q(lo) < a < b < Q(hi))
        check(v["status"] == ("loud" if k == "normal" else "quiet"))
    return audit(results)


def run(folder, lean=False):
    from .opacity_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "opacity.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "scales.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = opacity_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=opacity_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
