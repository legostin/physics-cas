"""Study 040. Check the selected experiments against an independent simulator."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, waves
from physics_cas.drive_models import check
from physics_cas.drive_search import serialize
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.waves_lean import LEMMAS, certificate

from .waves_inputs import SELECTED, rebuild, simulate

LEAN = ("checked", "coarse", "corrected")


def controls(r, parts):
    seed, fit, checked = (r[k] for k in ("seed", "fit", "checked"))
    check(
        waves.observe(seed, parts["next"]) == fit and waves.observe(fit, parts["hidden"]) == checked
    )
    check(seed["family"]["rank"] == 2 and fit["family"]["rank"] == 8)
    check(seed["plan"]["selected"] == SELECTED and len(seed["plan"]["trials"]) == 26)
    check(sum(t["rank"] == 8 for t in seed["plan"]["trials"]) == 9)
    check(seed["forecasts"]["mode"]["status"] == "unbounded_operator")
    check(seed["forecasts"]["repeat"]["status"] == "outer")
    check(checked["forecasts"] == fit["forecasts"] and checked["family"] == fit["family"])
    other = r["comparison"]
    check(other["family"] == checked["family"] and other["forecasts"] == checked["forecasts"])
    check(other["structure"]["matrices"] == checked["structure"]["matrices"])
    check(other["structure"]["continuum"] == r["corrected"]["structure"]["continuum"])
    for key, model, order in [
        ("comparison", "HN", 3),
        ("corrected", "HN", 5),
        ("reverse", "PR", 3),
    ]:
        report = r[key]
        check(report["joint_first_steps"]["compatible"])
        check(all(t["status"] == "witness" for t in report["validation"].values()))
        check(report["plan"] == seed["plan"])
        a = report["structure"]
        check(a["noncommuting"] and a["action"]["trials"][0]["forced_zero_diagonal"])
        check(len(a["action"]["trials"]) == 2 and "mass" in a["action"])
        same, different = ("shifted", "truncated") if model == "HN" else ("truncated", "shifted")
        check(a["references"][same]["representative_map"] is not None)
        check(a["references"][different]["excluded_by_trace"] == [0])
        for name, args in report["input"]["tests"].items():
            check(simulate(*args, order, model, False) == report["forecasts"][name]["witness"])
    coarse = r["coarse"]
    check(not coarse["joint_first_steps"]["compatible"])
    check(coarse["validation"]["mode"] == {"status": "excluded", "step": 1, "field": 0})
    check(
        all(
            coarse["validation"][k]["status"] == "witness" for k in ("held", "repeat", "pulse_test")
        )
    )
    return {
        "coarse_mode": coarse["forecasts"]["mode"]["bands"][0][0],
        "corrected_mode": r["corrected"]["forecasts"]["mode"]["bands"][0][0],
        "reading": coarse["input"]["observed"]["mode"][0][0],
        "full_rank_designs": 9,
        "all_designs": 26,
    }


def main(out, lean):
    cases, parts = rebuild()
    results = {}
    for name, spec in cases.items():
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(waves.study(spec)))
        results[name] = waves.audit(waves.replay(path))
    lab.write_file(out / "controls.json", lab.encode(controls(results, parts)))
    for name in LEAN:
        text = certificate(results[name])
        if lean:
            print("LEAN_VERIFIED", name, verify(text, theorem=THEOREM, also=LEMMAS), flush=True)
        lab.write_file(out / (name + ".lean"), text)
    model = waves.export(results["fit"], Q(3))
    lab.write_file(out / "mode.toml", serialize(model))
    run = lab.experiment(model)
    check(run.report["search"]["functional_rank"] == 2)
    lab.write_file(out / "mode.json", lab.encode(run.report))
    proof = lab.replay(out / "mode.json").certificate()
    if lean:
        print("LEAN_VERIFIED", "mode", verify(proof), flush=True)
    lab.write_file(out / "mode.lean", proof)
    print("WAVES_CHECKS_OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    main(a.out, a.verify)
