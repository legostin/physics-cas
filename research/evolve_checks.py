"""Join the reproducible controls of study 084 with the external data digest."""

import argparse
import hashlib
import json
from datetime import date, timedelta
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import evolve_lean, lab, workflow
from physics_cas.lean import verify
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave
from physics_cas.synthesis_lean import THEOREM

from .evolve_audit import cross_check, gravity
from .evolve_inputs import COMPARE, FLOW, NAMES, OUT, inputs, load, recipe
from .tone_source import HASH, SOURCE

KEYS = ["toy", "example", "coarse", *NAMES, *(k + "Clocks" for k in COMPARE), "forecast"]
PROOFS = list(KEYS)


def external(results):
    # The source archive has its own replay command. Bind each summary to
    # the exact input as well as to the digest of that archive.
    z = json.loads((OUT / "source.json").read_text())
    check(z["archive"] == SOURCE and z["sha256"] == HASH and z["records"] == 102 and z["gate"] == 2)
    check(set(z["trials"]) == set(NAMES))
    table = {}
    for k, r in z["trials"].items():
        v = results[k]
        check(hashlib.sha256(lab.encode(v["input"]).encode()).hexdigest() == r["input_sha256"])
        check(
            r["count"]
            == r["pass_all"] + r["fail_all"]
            == r["pass_center"] + r["fail_center"]
            == 102
        )
        check(r["fail_all"] == {"center": 6, "up": 2, "down": 1}.get(k, 0))
        check(r["fail_center"] == int(k == "down"))
        lo, hi = map(Q, r["margin"])
        check(lo <= hi and (lo >= 0 if not r["fail_all"] else hi < 0))
        check((Q(r["center_margin"]) < 0) == (k == "down"))
        o = v["orbit"]
        check(o["status"] == "bounded")
        w = Wave.load(o["reference"])
        e, f = map(Q, o["energy"]["range"])
        a, b = map(Q, v["potential"]["budget"])
        check(0 < e <= f and (e > b if k == "outside" else f <= a))
        check(Q(o["total_error"]) < Q(".0011"))
        table[k] = {
            "energy_percent": [str(e / b), str(f / a)],
            "twist": str(w.m),
            "periods": list(map(str, (w.fast, w.slow))),
            "signal_error": o["total_error"],
            "source_windows": r["pass_all"],
            "source_centers": r["pass_center"],
        }
    check(
        {
            k
            for k in NAMES
            if table[k]["source_windows"] == 102 and results[k]["status"] == "bounded"
        }
        == set(COMPARE)
    )
    return table


def validate(results):
    check(FLOW.read_text() == recipe() and all(load(k) == v for k, v in inputs().items()))
    values = external(results)
    clocks = {}
    for k in COMPARE:
        data = results[k + "Clocks"]
        check(data["input"] == results[k]["input"] | {"channels": data["input"]["channels"]})
        check(data["status"] == "compatible")
        for name, n in (("E3_E2", 11), ("E3_Cs", 82)):
            d = data["channels"][name]
            check(d["count"] == n and d["status"] == "possible")
            low, high = map(Q, d["fit"]["required"])
            check(Q(d["constant"]["required"][1]) < low <= high <= 2)
            clocks.setdefault(name, {"control": d["constant"]["required"], "fits": {}})["fits"][
                k
            ] = d["fit"]["required"]
    plan = results["forecast"]["plan"]
    check(plan["status"] == "separated" and plan["spacing"] == 32 and plan["candidates"] == 21870)
    check(Q(plan["gap"]) > Q("2.28") and Q(plan["halfwidth_limit"]) * 4 == Q(plan["gap"]))
    dates = [(date(1858, 11, 17) + timedelta(days=int(Q(t)))).isoformat() for t in plan["times"]]
    check(dates == ["2027-10-23", "2027-11-24", "2027-12-26"])
    forces = gravity(results)
    for i in range(3):
        v = forces["trials"]
        check(
            Q(v["low"]["dates"][i][1])
            < Q(v["base"]["dates"][i][0])
            < Q(v["base"]["dates"][i][1])
            < Q(v["flip"]["dates"][i][0])
        )
    return {
        "numerical": cross_check(results),
        "orbits": values,
        "receivers": clocks,
        "gravity": forces,
        "calendar": {"dates": dates, "plan": plan},
    }


def run(folder, lean=False):
    from .evolve_figure import figure

    flow = workflow.run(FLOW)
    results = flow["results"]
    z = validate(results)
    lab.write_file(folder / "evolve.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(z))
    lab.write_file(folder / "prediction.svg", figure(z))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
    for k in PROOFS:
        p = evolve_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=evolve_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
