"""Generate the reproducible study, independent controls and Lean arithmetic."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, radiative, radiative_lean, workflow
from physics_cas.casimir_shells import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .radiative_audit import audit
from .radiative_inputs import FLOW, controls, exports, inputs, load, recipe, updates

PROOFS = [
    "demo",
    "findscan0",
    "findscan1",
    "findflip0",
    "findflip1",
    "few",
    "negative",
    "wide",
    "edge",
    "three",
    "four",
    "loopThree",
    "loopFour",
    "heavyThree",
    "heavyFour",
    "heavyTen",
    "ten",
    "saddle",
    "tilt",
    "align",
    "coarse",
]


def validate(results):
    models = inputs()
    check(FLOW.read_text() == recipe() and list(models) == PROOFS)
    check(models.keys() == {k for k, v in results.items() if v["format"] == radiative.FORMAT})
    check(all(load(k) == m for k, m in models.items()))
    check(all(results[k]["status"] == s for k, (_, s) in controls().items()))
    check(all(results[k]["status"] == s for k, (_, _, s) in (exports() | updates()).items()))
    expected = {"saddle": 32, "maximum": 16, "clock": 7, "passes": 9}
    for k in (*exports(), "negative"):
        z = results[k]
        check(z["shapes"] == 16 and z["from_flips"] == 42 and z["counts"] == expected)
        check(z["minimum"] == 18 and z["all_phases"])
        check(16 < Q(z["demand"]) < 17)
        check(
            sorted(t["dimension"] for t in z["rows"] if t["verdict"] == "passes")
            == [18, 19, 19] + 6 * [20]
        )
    check(
        sum(not t["sign_flips"] and t["verdict"] == "passes" for t in results["negative"]["rows"])
        == 5
    )
    check(results["few"]["all_phases"] and results["few"]["shapes"] == 1)
    check(results["wide"]["counts"] == expected | {"passes": 5, "open": 4})
    check(results["edge"]["counts"] == expected | {"passes": 5, "clock": 11})
    check(results["wide"]["all_phases"] and results["edge"]["all_phases"])
    check(results["align"]["rows"][0]["verdict"] == "clock")
    check(results["saddle"]["rows"][0]["verdict"] == "saddle")
    check(all(results[k]["rows"][0]["loop"][1]["newton"] for k in ("three", "four", "ten")))
    # The stress interval covers H <= 20 GeV, M >= 510998 eV, |g| >= 1.
    check(Q(20 * 10**9, 510998) ** 4 < Q(models["heavyThree"]["weight"][1]))
    return audit(results)


def run(folder, lean=False):
    from .radiative_figure import figure

    z = workflow.run(FLOW)
    results = z["results"]
    metadata = validate(results)
    lab.write_file(folder / "radiative.json", lab.encode(z))
    lab.write_file(folder / "controls.json", lab.encode(metadata))
    lab.write_file(folder / "selection.svg", figure(results, metadata))
    for k, v in ((k, results[k]) for k in PROOFS):
        lab.write_file(folder / f"{k}.json", lab.encode(v))
    for k in PROOFS:
        p = radiative_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=radiative_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
