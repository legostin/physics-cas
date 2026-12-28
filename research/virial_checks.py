"""Scripted discovery and replay of study 086."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, virial_lean, workflow
from physics_cas.lean import verify
from physics_cas.mixing_cover import check
from physics_cas.synthesis_lean import THEOREM

from .virial_audit import audit
from .virial_figure import figure
from .virial_inputs import FLOW, inputs, load, recipe


def validate(results):
    check(FLOW.read_text() == recipe() and all(spec == load(k) for k, spec in inputs().items()))
    out = audit(results)
    cases = {}
    for k in inputs():
        r = results[k]
        g = r["guard"]
        item = {"status": r["status"], "domain": g["well"]["status"]}
        if "plan" in r:
            p = r["plan"]
            item |= {"count": p["turns"], "forced": p["forced"], "curvature": g["curvature"]}
            if p["strongest"]:
                item["top"] = p["strongest"][0]
                check(item["top"]["rows"] == [0, 1, 2])
                check(
                    item["top"]["sign"]
                    == (
                        -1
                        if k
                        in (
                            "other",
                            "strip",
                            "negative",
                            "mean",
                            "light",
                            "wide",
                            "limited",
                            "demo",
                            "tight",
                            "loose",
                            "signed",
                        )
                        else 1
                    )
                )
        cases[k] = item

    def least(k):
        return Q(cases[k]["top"]["minimum"])

    check(least("negative") > least("strip") > Q(".01421") > least("mean") > Q(".00993"))
    check(least("positive") > least("mirror") > Q(".01887") > least("reverse") > Q(".01319"))
    check(least("wide") > Q(".00144") and least("other") > least("future") > Q(".00177"))
    check(cases["heavy"]["domain"] == "open" and cases["limited"]["domain"] == "assumed")
    check(cases["weak"]["domain"] == "trapped" and cases["weak"]["forced"] == 0)
    return out | {"cases": cases}


def run(folder, lean=False):
    flow = workflow.run(FLOW)
    results = flow["results"]
    z = validate(results)
    lab.write_file(folder / "virial.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(z))
    lab.write_file(folder / "sign.svg", figure(z))
    for k in inputs():
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
    for k in inputs():
        p = virial_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=virial_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
