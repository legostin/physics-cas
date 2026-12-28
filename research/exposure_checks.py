"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import exposure, exposure_lean, lab, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .exposure_audit import audit
from .exposure_inputs import (
    FLOW,
    controls,
    exports,
    inputs,
    library,
    load,
    recipe,
    updates,
)

PROOFS = [
    "demo",
    "fitplusscan0",
    "fitminusscan0",
    "fitplusscan1",
    "fitminusscan1",
    "fitplusflip0",
    "fitminusflip0",
    "fitplusflip1",
    "fitminusflip1",
    "visible",
    "heavy",
    "zero",
    "free",
    "uniform",
    "loose",
    "small",
    "allLight",
    "passes",
]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and list(controls() | exports() | updates()) == PROOFS)
    check(set(PROOFS) == {k for k, v in results.items() if v["format"] == exposure.FORMAT})
    check(all(t == load(k) for k, t in models.items()))
    check(all(results[k]["status"] == s for k, (_, s) in controls().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    limits = {}
    for key, (src, _, _) in exports().items():
        w, z = results[src], results[key]
        check(src in library() and w["all_phases"] and w["shapes"] == 16)
        check(
            Counter(r["total"]["status"] for r in w["rows"])
            == {"minimum": 16, "saddle": 32, "maximum": 16}
        )
        check(z["counts"] == {"excluded": 64})
        check(z["input"]["source"] == w["input"] and z["input"]["scale"] == w["input"]["scale"])
        for u, v in zip(w["rows"], z["rows"], strict=True):
            check(u["id"] == v["id"] and ("spectrum" in v) == (u["total"]["status"] == "minimum"))
            if "spectrum" in v:
                check(v["limit"]["proof"]["status"] == "excluded")
            else:
                check(Q(v["direction"]["weight_min"]) > 5000)
        for n, row in z["gravity"]["dimensions"].items():
            data = {
                "motion": row["motion_ev"],
                "stability": row["stability_ev"],
                "reduced": row["minimal"]["reduced_ev"],
                "conventional": row["minimal"]["conventional_ev"],
                "initial": row["initial"]["reduced_ev"],
            }
            if "graviton" in row:
                data.update(
                    graviton=row["graviton"]["reduced_ev"],
                    coupled=row["graviton"]["if_below_reduced"]["reduced_ev"],
                )
            m = limits.setdefault(n, {})
            for name, value in data.items():
                m[name] = max(m.get(name, 0), value)
    check(limits.keys() == {"15", "18", "19", "20"})
    check(max(t["motion"] for t in limits.values()) == 7943000)
    check(max(t["initial"] for t in limits.values()) == 134564066)
    check(max(t["coupled"] for t in limits.values()) == 39330436)
    check(max(t["reduced"] for t in limits.values()) == 19131132914)
    check(max(t["conventional"] for t in limits.values()) < 102000000000)
    for key, count in [
        ("visible", 9),
        ("heavy", 5),
        ("zero", 11),
        ("small", 16),
        ("allLight", 64),
        ("passes", 5),
    ]:
        check(results[key]["counts"]["excluded"] == count)
    z = results["demo"]["rows"][0]
    check(z == next(t for t in results["heavy"]["rows"] if z["id"] == t["id"]))
    check(z["limit"]["upper_ev"] == 351000)
    check(results["uniform"]["rows"][0]["limit"]["upper_ev"] == 223000)
    for key in ("low", "high"):
        w = z[key]["witness"]
        check(w["indices"] == [0, 1, 3] and Q(w["gap"]) > Q("8.41") and Q(w["upper"]) < Q("3.4"))
    samples = audit(results)
    check(sum(map(len, samples.values())) == 33)
    return {
        "cases": 512,
        "motions": 128,
        "directions": 384,
        "ceilings_ev": limits,
        "samples": samples,
    }


def run(folder, lean=False):
    from .exposure_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "exposure.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "bounds.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in PROOFS):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = exposure_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=exposure_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
