"""Reproduce the two-clock comparison with a separate audit of every exclusion."""

import argparse
import json
from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, predict_lean, relay, workflow
from physics_cas import relay_fit as fit
from physics_cas.lean import verify
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave
from physics_cas.synthesis_lean import THEOREM

from .mixing_gravity import mission_wave
from .predict_audit import check_cover
from .predict_inputs import (
    CASES,
    CONTROL,
    EX,
    FLOW,
    OUT,
    ROOT,
    SUPPORT,
    WITNESSES,
    load,
    query,
)
from .predict_source import candidate
from .relay_inputs import inputs
from .tone_source import HASH, SOURCE

KEYS = [*CASES, *WITNESSES]
PROOFS = ["order", "size", "fixed", "some", "centers", "entire", "joint", "fast", "long", "drop"]
PAIRS = {"some": "short", "centers": "mid", "entire": "fast"}


def measure(signal, rows, mode, gate):
    if mode == "center":
        rows = {i: replace(r, l=(r.l + r.r) / 2, r=(r.l + r.r) / 2) for i, r in rows.items()}
    ext = {i: fit.trace(signal, r.l, r.r, Q(1, 10000)) for i, r in rows.items()}
    z = fit.decision(rows, ext, [gate], every=mode == "all")
    test = z["gates"][str(gate)]
    return {
        "required": z["required"],
        "level": z["level_at_upper"],
        "active": test["inner"]["active"],
        "gate": str(gate),
        "status": test["status"],
        "count": len(rows),
    }


def signals(results):
    summary = json.loads((OUT / "source.json").read_text())
    check(
        summary["archive"] == SOURCE and summary["sha256"] == HASH and summary["support"] == SUPPORT
    )
    check(set(summary["trials"]) == set(WITNESSES))
    old = inputs()
    parent = results["opened"]
    check(parent["input"] == old["frozen"] | old["standard"])
    rows = {k: relay.readings(v) for k, v in parent["input"]["observations"].items()}
    out = {}
    for name, (T, mode, n) in WITNESSES.items():
        v = summary["trials"][name]
        r = results[name]
        check(v["model"] == candidate(name, r, Q("521.185")))
        check(r["status"] == "counterexample" and v["sampling"] == mode)
        check(v["energy"] == r["energy"] and Q(v["minimum"]) > 0)
        check(
            sum(v["counts"].values()) == n
            and set(v["counts"]) <= ({"some", "all"} if mode == "some" else {"all"})
        )
        if n != 102:
            check(Q(v["late_gap"]) > 26)
        raw = v["model"]["wave"]
        w = replace(Wave.load(raw), drift=Q(0), offset=Q(0))
        check(w.slow <= T)

        def assess(label, profile, k, w=w, mode=mode):
            c = Q(parent["channels"][label]["profiles"][profile])
            return measure(fit.Signal(w, c), rows[label], mode, k)

        e = assess("E3_E2", "mixPPP", Q(CONTROL))
        check(e["count"] == 11 and Q(e["required"][1]) < Q(CONTROL))
        cs = {x: assess("E3_Cs", x, Q(2)) for x in ("mixPPP", "mixPPN")}
        check(all(z["count"] == 82 and z["status"] == "possible" for z in cs.values()))
        out[name] = {
            "slow": raw["slow"],
            "fast": raw["fast"],
            "source_rows": n,
            "sampling": mode,
            "ratio": e,
            "caesium": cs,
            "satellite": mission_wave(raw),
        }
    return out


def start_point():
    # The numerical search was originally run on three receiver rows only.
    s = load("hypothesis")
    full = load("fast_base")
    check(s["source"] == full["source"] and s["sampling"] == full["sampling"] == "all")
    target = s["target"]
    rows = target["rows"]
    check(set(rows) == {"r001", "r004", "r007"})
    check(full["target"] == target | {"rows": full["target"]["rows"]})
    check(all(v + ["0"] == full["target"]["rows"][k] for k, v in rows.items()))
    hint = json.loads((EX / "frontier.json").read_text())
    slow, fast = map(Q, (hint["slow"], hint["fast"]))
    a, b, c, d = map(Q, hint["box"])
    check(1 / slow == (a + b) / 2 and 1 / fast == (c + d) / 2 and fast < slow <= 9750)
    return {"slow": str(slow), "fast": str(fast), "rows": sorted(rows)}


def validate(results):
    start = start_point()
    record = signals(results)
    for k in KEYS:
        x = results[k]
        base = load(k + "_base")
        check(
            results[k + "_base"]["input"] == base and results[k + "_base"]["status"] == "unresolved"
        )
        check(x["input"] == base | load(k + ("_proof" if k in CASES else "_wave")))
        mode = base["sampling"]
        check(base["target"] == query(mode, CASES[k][2] if k in CASES else "control"))
    old = json.loads((ROOT / "reports/mixing/controls.json").read_text())["all_102_at_two"]
    check({"a", "b"} <= set(old))
    audits = {}
    for k, (T, mode, _, n, tol, f, j) in CASES.items():
        r = results[k]
        expected = "implied" if k in ("order", "size") else "incompatible"
        s = r["input"]["source"]
        check(s["law"]["period"] == T and s["law"]["fraction"] == f and s["jump"] == j)
        check(r["status"] == expected and r["input"]["sampling"] == mode and n == 102)
        check(Q(f) >= Q(1, 100) and Q(tol) >= 2 and j >= 0 and T >= 7600)
        audits[k] = check_cover(r) | {
            "period": T,
            "sampling": mode,
            "k": str(tol),
            "fraction": f,
            "jump": j,
        }
    limits = {}
    for a, b in PAIRS.items():
        l, h = audits[a]["period"], record[b]["slow"]
        check(Q(l) < Q(h) < Q(l) * Q("1.016"))
        check(record[b]["sampling"] == audits[a]["sampling"] and record[b]["source_rows"] == 102)
        limits[a] = {"excluded_through": l, "witness_at": h, "example": b}
    return {
        "source_feasible": ["a", "b"],
        "control": CONTROL,
        "periods": limits,
        "examples": record,
        "proposal": start,
        "cover": audits,
        "leaves": sum(v["leaves"] for v in audits.values()),
        "matrices": sum(v["matrices"] for v in audits.values()),
    }


def run(folder, lean=False):
    flow = workflow.run(FLOW)
    r = flow["results"]
    checks = validate(r)
    from .predict_figure import figure

    lab.write_file(folder / "predict.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(checks))
    lab.write_file(folder / "curve.svg", figure(checks))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(r[k]))
    for k in PROOFS:
        proof = predict_lean.from_checked(r[k])
        lab.write_file(folder / f"{k}.lean", proof)
        if lean:
            print(k, verify(proof, theorem=THEOREM, also=predict_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    run(args.folder, args.verify)
