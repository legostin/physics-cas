"""Independent checks on clock contrasts and on the mapping into the survey."""

import json
from collections import Counter
from fractions import Fraction as Q

from physics_cas.tone_circle import check

from .mirror_controls import independent
from .tone_inputs import CASES, GAIN, PERIODS, PLANCK_EV_S, RESPONSE, ROOT, SUPPORT


def check_losses(results, info):
    record = info["leave_one_out"]
    trials = record["experiments"]
    common = set(range(trials))
    caps = []
    check(set(record["cover"]) == {"line400", *SUPPORT})
    for name, entry in sorted(record["cover"].items()):
        r = results[name]
        check(r["upper"] == entry["upper"])
        deps = entry["dependencies"]
        check({str(k) for *_, k in r["outer"]["cover"]} == set(deps))
        support = set().union(*deps.values())
        check(
            support and support <= set(range(trials)) and not support.intersection(entry["omitted"])
        )
        check(info["checks"][name]["samples"] + len(entry["omitted"]) == trials)
        common.intersection_update(support)
        caps.append(Q(r["upper"]))
    check(not common and record["maximum"] == str(max(caps)) == results["loss"]["upper"])
    return {"single_loss": str(max(caps)), "exposed_rows": sorted(common), "branches": len(caps)}


def independent_test(profiles, r):
    """Intervals in a different basis, avoiding the matrix and corner compiler."""
    p = r["projection"]
    period = r["input"]["period"]
    factor = GAIN * period**2
    check(p["amplitude_factor"] == str(factor) and p["profiles"] == len(profiles))
    inner, outer = map(Q, (r["inside"], r["upper"]))
    extra = "leakage" in r["input"]["field"]
    counts = {}
    for f, data in p["fractions"].items():
        gain = Q(f) * factor
        totals = []
        for key, uncertain in (("nominal", False), ("box", True)):
            counts_here = Counter()
            v = []
            for n, _, h, l, c in profiles:
                mid = abs(77 * h + 23 * l) * 10
                rad = (10 * abs(h - l) + (7 * abs(c) if extra else 0)) if uncertain else 0
                small = Q(max(0, mid - rad), 1000 * n) * gain
                large = Q(mid + rad, 1000 * n) * gain
                if small > outer:
                    counts_here["rejected"] += 1
                    continue
                counts_here["inside" if large <= inner else "gap"] += 1
                v.append(Q(abs(c), n) * gain)
            check(Counter(data[key]) == counts_here)
            expect = [str((5 if uncertain else 6) * min(v)), str((7 if uncertain else 6) * max(v))]
            check(data["enclosure"][key]["hull"] == expect)
            totals.append(counts_here["rejected"])
        counts[f] = totals
    return counts


def controls(results):
    info = json.loads((ROOT / "reports/tone/source.json").read_text())
    safety = check_losses(results, info)
    for key in (*CASES, *SUPPORT):
        r = results[key]
        g = info["checks"][key]
        check(g["valid_inner"] == g["samples"] and g["contrasts"] == len(r["input"]["cuts"]))
        check(all(r[k]["converged"] for k in ("inner", "outer")))
        check(Q(r["input"]["response"]) == RESPONSE)
    check(all(results["swapped"][k] == results["line400"][k] for k in ("inside", "upper")))
    profiles = [a for a in independent([1, 2, 3]) if all(a)]
    check(len(profiles) == 2266)
    counts = {k: independent_test(profiles, r) for k, r in results.items() if "projection" in r}
    for p in PERIODS:
        check(Q(results[f"flat{p}"]["upper"]) < Q(results[f"line{p}"]["upper"]))
    return {
        "coverage": safety,
        "profiles": len(profiles),
        "rejected_nominal_box": counts,
        "energy_eV": {str(p): str(PLANCK_EV_S / (2 * 86400 * p)) for p in PERIODS},
        "local_scale": {str(p): str(GAIN * p * p) for p in PERIODS},
    }
