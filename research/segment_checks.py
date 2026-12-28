"""Run the family tests, archive the design witnesses and verify Lean sources."""

import argparse
from datetime import date, timedelta
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, segment_lean, workflow
from physics_cas.lean import verify
from physics_cas.mixing_cover import check
from physics_cas.synthesis_lean import THEOREM

from .segment_audit import history, test_arcs
from .segment_inputs import CASES, FLOW, MODELS, TRIPLE, examples, inputs, load, recipe

KEYS = [*examples(), *MODELS, *CASES]
PROOFS = list(KEYS)


def iso(t):
    return (date(1858, 11, 17) + timedelta(days=int(Q(t)))).isoformat()


def validate(results):
    check(FLOW.read_text() == recipe() and all(v == load(k) for k, v in inputs().items()))
    records = history(results)
    audit = test_arcs(results, CASES)
    plans = {}
    for key in CASES:
        result = results[key]
        p = result["plan"]
        i, j = p["labels"]
        check(all(result["input"]["models"][k] == results[k]["input"] for k in (i, j)))
        lo, hi = map(Q, p["halfwidth"])
        check(0 <= lo <= hi)
        check(lo <= Q(".2"))
        if key in ("twins", "first"):
            t = p["triple"]["clock"]
            a, b = map(Q, t["common"])
            check(a < Q("-7.29") and b > Q("-4.55") and result["status"] == "alias" and hi == 0)
        elif key in ("blind", "close"):
            check(result["status"] == "unresolved" and lo == 0 < hi)
        else:
            check(result["status"] == "separated" and lo > 0)
        obs = p["observations"]
        records_at = [
            {"date": iso(v["time"]), "instrument": v["instrument"], "weight": v["weight"]}
            for v in obs
        ]
        check(len(obs) <= 9)
        instruments = result["input"]["calendar"]["instruments"]
        for name, r in instruments.items():
            group = [v for v in obs if v["instrument"] == name]
            if r["background"] != "zero":
                check(sum(Q(m["weight"]) for m in group) == 0)
            if r["background"] == "line":
                check(sum(Q(m["weight"]) * Q(m["time"]) for m in group) == 0)
        plans[key] = {
            "bounds": p["halfwidth"],
            "status": result["status"],
            "rows": p["count"],
            "observations": records_at,
            "intervals": {k: r["interval"] for k, r in p["contrast"].items()},
        }
        if "triple" in p:
            plans[key]["triple"] = p["triple"]

    def bounds(k):
        return tuple(map(Q, plans[k]["bounds"]))

    check(Q(".01215") < bounds("year")[0] <= bounds("year")[1] < Q(".01742"))
    check(Q(".09194") < bounds("later")[0] <= bounds("later")[1] < Q(".1041"))
    check(bounds("joint")[0] > Q(".0924") > bounds("absolute")[0])
    check(bounds("joint")[0] > bounds("drift")[0] > bounds("noisy")[0])
    check([r["date"] for r in plans["sign"]["observations"]] == TRIPLE)
    signed = plans["sign"]["triple"]["fall"]["families"]
    check(
        Q(signed["main"]["range"][0]) > Q(".006") and Q(signed["mirror"]["range"][1]) < Q("-.014")
    )
    check(
        [v["date"] for v in plans["year"]["observations"]]
        == ["2027-02-10", "2027-03-14", "2027-11-25", "2027-12-27"]
    )
    check(plans["year"]["rows"] == 334 and plans["later"]["rows"] == 3256)
    return {"direct": audit, "historical": records, "plans": plans}


def run(folder, lean=False):
    from .segment_figure import figure

    flow = workflow.run(FLOW)
    results = flow["results"]
    z = validate(results)
    lab.write_file(folder / "segment.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(z))
    lab.write_file(folder / "design.svg", figure(z))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
    for k in PROOFS:
        p = segment_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", p)
        if lean:
            print(k, verify(p, theorem=THEOREM, also=segment_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
