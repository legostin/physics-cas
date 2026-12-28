"""Replay the saddle search, direct checks and rational side conditions."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, saddle_lean, workflow
from physics_cas.lean import verify
from physics_cas.mixing_cover import check
from physics_cas.synthesis_lean import THEOREM

from .saddle_audit import audit
from .saddle_inputs import CASES, FLOW, controls, inputs, load, readings, recipe

KEYS = [*controls(), *CASES, *readings()]


def validate(results):
    check(FLOW.read_text() == recipe() and all(v == load(k) for k, v in inputs().items()))
    out = audit(results)
    cases = {}
    for k in KEYS:
        r = results[k]
        E, F = map(Q, r["common"]["potential"]["budget"])
        t = {}
        for key, x in r["trials"].items():
            d = {field: x[field] for field in ("status", "inertia", "symmetry", "growth_days")}
            d["height_in_budgets"] = [str(Q(x["height"][0]) / F), str(Q(x["height"][1]) / E)]
            if "energy_lower" in x:
                d["energy_in_budgets"] = [
                    str(Q(x["energy_lower"]) / F),
                    str(Q(x["energy_upper"]) / E),
                ]
                d["path_in_budgets"] = str(Q(x["path_upper"]) / E)
                d["connected"] = x["connected"]
            t[key] = d
        case = {"trials": t, "status": r["status"]}
        if "witness" in r:
            w = r["witness"]
            case["witness"] = {
                key: w[key] for key in ("charts", "signs", "connected", "same_clock", "difference")
            }
            case["witness"]["minimum"] = w["plan"]["strongest"][0]["minimum"]
            check(
                w["connected"] == (k != "detached")
                and w["same_clock"] == (k in ("exact", "detached"))
            )
        cases[k] = case
    check(
        cases["highMinus"]["witness"]["signs"] == [-1, 1]
        and cases["highPlus"]["witness"]["signs"] == [1, -1]
    )
    for k, chart in (("highMinus", "s01"), ("highPlus", "s10")):
        w = cases[k]["witness"]
        p = cases[k]["trials"][chart]
        check(w["charts"] == ["s00", chart] and Q(w["difference"]) < Q("0.000847"))
        check(p["inertia"] == "saddle" and Q(p["path_in_budgets"]) < Q(".0075"))
        check(Q(p["energy_in_budgets"][1]) < Q(".996"))
        check(all(4192 < Q(x) / Q("365.25") < 4193 for x in p["growth_days"]))
    check(Q(cases["lower"]["trials"]["s01"]["energy_in_budgets"][0]) > Q("1.003"))
    check(Q(cases["upper"]["trials"]["s01"]["energy_in_budgets"][1]) < Q(".999"))
    check(cases["lower"]["trials"]["s01"]["status"] == "over_budget")
    check(cases["narrow"]["trials"]["s01"]["status"] == "unresolved")
    check(cases["first"]["trials"]["s01"]["status"] == "center_above")
    check(
        results["signed"]["opening"]["s00"]["excluded"]
        and not results["signed"]["opening"]["s01"]["excluded"]
    )
    return out | {"cases": cases}


def run(folder, lean=False):
    from .saddle_figure import figure

    flow = workflow.run(FLOW)
    results = flow["results"]
    z = validate(results)
    lab.write_file(folder / "saddle.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(z))
    lab.write_file(folder / "ambiguity.svg", figure(z))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
    for k in KEYS:
        p = saddle_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=saddle_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
