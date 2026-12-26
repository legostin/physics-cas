"""Offline recomputation of the selection, comparisons and per-quadrant checks in 072."""

import json
from fractions import Fraction as Q

from physics_cas.campaign_lean import Certificates
from physics_cas.dual_scale import check
from physics_cas.sweep_basis import periods
from physics_cas.sweep_lean import LEMMAS, phase
from physics_cas.sweep_solver import threshold
from physics_cas.synthesis_lean import _real

from .sweep_inputs import BANDS, GRID, PROBES, ROOT, SPLITS
from .tone_source import HASH, SOURCE


def source():
    return json.loads((ROOT / "reports/sweep/source.json").read_text())


def validate(r, grid=None):
    base = r["null"]
    h, w = map(Q, base["contrast"])
    check(w > 0 and list(map(Q, base["cost"])) == [h / w, h / w])
    scores = {Q(k): Q(v) for k, v in r["scores"].items()}
    if grid:
        check(set(scores) == set(grid))
    key = min(scores, key=lambda k: (scores[k], k))
    check(str(key) == r["picked"])
    for p, panel in r["probes"].items():
        a, b = map(Q, panel["cost"])
        check(0 <= a <= b <= Q(panel["polygon"]) <= h / w)
        check(scores[Q(p)] == b and Q(panel["lower"]) == threshold(panel["cuts"]) <= b)
    check(key in scores and str(key) in r["probes"])
    if "test" not in r:
        return None
    t = r["test"]
    check(t["period"] == str(key))
    lo, hi = map(Q, t["cost"])
    a, b = map(Q, t["null"])
    check(0 <= lo <= hi and 0 <= a == b)
    check(
        t["status"]
        == ("refuted" if lo > scores[key] else "inside" if hi <= scores[key] else "unresolved")
    )
    check(t["comparison"] == ("worse" if lo > b else "better" if hi < a else "unresolved"))
    return {
        "period": str(key),
        "train": str(scores[key]),
        "test": t["cost"],
        "null": t["null"][0],
        "ratio": [str(lo / b), str(hi / b)],
        "status": t["status"],
        "comparison": t["comparison"],
    }


def controls(results, meta):
    check(meta["sha256"] == HASH and meta["doi"] == SOURCE and meta["rows"] == 94)
    for k in BANDS:
        n = results[k]["band"]["cells"]
        check(n * meta["rows"] == meta["checked"][k] and not results[k]["band"]["gaps"])
    grid = periods({"grid": GRID})[1]
    check(len(grid) == 181)
    fixed = meta["probes"]
    for r in fixed.values():
        validate(r, map(Q, PROBES))
        check(len(r["probes"]) == len(PROBES))
    vals = {}
    for n in SPLITS:
        r = meta["splits"][str(n)]
        check(r["test"]["size"] == 94 - n)
        vals[str(n)] = validate(r, grid)
    full = meta["splits"]["94"]
    validate(full, grid)
    histogram = meta["omissions"]["histogram"]
    deletions = meta["omissions"]["at_most_two"]
    check(sum(histogram.values()) == 94 and sum(n for k, n in histogram.items() if Q(k) <= 2) == 1)
    check(len(deletions) == 1 and histogram[full["null"]["cost"][0]] == 91)
    single = next(iter(deletions.values()))
    cost = single["fit"]["cost"][0]
    check(histogram[cost] == 1 and Q(cost) <= 2 and Q(single["mjd"]) == Q("58280.5"))
    injected = validate(meta["injected"], grid)
    check(injected["period"] == "200" and injected["comparison"] == "better")
    check(all(r["comparison"] == "worse" for r in vals.values()))
    best = full["picked"]
    lower = Q(results["span"]["band"]["lower"])
    upper = Q(full["scores"][best])
    check(lower <= upper)
    for k, p in fixed["free"]["probes"].items():
        check(lower <= Q(p["cost"][1]))
        if Q(k) >= 250:
            check(Q(results["long"]["band"]["lower"]) <= Q(p["cost"][1]))
    return {
        "held": vals,
        "injection": injected,
        "grid_points": len(grid),
        "winner": best,
        "cost_all_periods": [str(lower), str(upper)],
        "single_deletion": {"mjd": single["mjd"], "null": cost, "trials": sum(histogram.values())},
        "null": full["null"]["cost"][0],
        "worse": sum(r["comparison"] == "worse" for r in vals.values()),
        "refuted": sum(r["status"] == "refuted" for r in vals.values()),
    }


def compare_proof(results, meta):
    data = controls(results, meta)
    proof = Certificates()
    for k in PROBES:
        p = meta["probes"]["free"]["probes"][str(Q(k))]
        phase(proof, p["cuts"], Q(p["lower"]))
        proof.number(f"{_real(Q(p['lower']))} ≤ {_real(Q(p['cost'][1]))}")
    for item in data["held"].values():
        proof.number(f"{_real(Q(item['null']))} < {_real(Q(item['test'][0]))}")
        if item["status"] == "refuted":
            proof.number(f"{_real(Q(item['train']))} < {_real(Q(item['test'][0]))}")
    a = data["injection"]
    proof.number(f"{_real(Q(a['test'][1]))} < {_real(Q(a['null']))}")
    return (
        "-- Fixed-period cuts and comparisons of compiled residual bounds.\n"
        "-- Regression, time windows and the mapping from measurements are external.\n"
        "import PhysicsCAS.Sweep\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
