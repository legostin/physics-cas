"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, phase_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .phase_audit import audit
from .phase_inputs import FLOW, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "lower",
    "up",
    "exact",
    "wide",
    "few",
    "common",
    "upper",
    "tighter",
    "reduced",
    "early",
    "large",
]


def validate(results):
    check(FLOW.read_text() == recipe() and inputs().keys() <= results.keys())
    check(all(t == load(k) for k, t in inputs().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    for k, side, x in (
        ("lower", "lower", "1/1000"),
        ("common", "lower", "7/5000"),
        ("upper", "upper", "3/50"),
        ("tighter", "upper", "1/20"),
        ("demo", "lower", "1"),
        ("up", "upper", "3"),
    ):
        check(results[k]["strict"] == {side: x})
    for k, n in (
        ("lower", [504, 744, 27, 49]),
        ("common", [496, 687, 26, 45]),
        ("upper", [478, 22, 56]),
        ("tighter", [584, 31, 87]),
    ):
        z = results[k]
        check([len(v["cells"]) for v in z["tests"]] == n)
        check(all(Q(v["margin"]) > Q("0.0016") for v in z["tests"]))
        r = z["reduction"]
        check(r["triple"] == [1, 2, 5] and Q(r["curvature"]) == Q(5387881, 416574900))
        check(all(Q(t["global"]["amplitude"]) < 66 for t in r["cases"]))
    r = results["lower"]["reduction"]
    check([v["method"] for v in r["cases"]] == ["pair"] * 3 + ["phase"] * 2)
    check(Q(r["cases"][1]["constraint"]["margin"]) > Q("0.0219"))
    c = results["common"]["reduction"]["cases"][0]
    check(c["method"] == "contrast" and Q(c["margin"]) > Q("0.2704"))
    for k in ("early", "reduced", "few", "large", "wide", "exact"):
        check(
            results[k]["by"] == ("baseline" if k == "early" else "phase")
            and "strict" not in results[k]
        )
    return audit(results)


def run(folder, lean=False):
    from .phase_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "phase.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "windows.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in inputs()):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = phase_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=phase_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
