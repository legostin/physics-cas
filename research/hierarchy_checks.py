"""Reproduce 077 from aggregate contrasts, without local copies of the published data."""

import argparse
import json
import tomllib
from fractions import Fraction as Q
from itertools import combinations, pairwise
from pathlib import Path

from physics_cas import hierarchy_lean, lab, workflow
from physics_cas.hierarchy_fit import check, price, query
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.tone_data import PI

from .hierarchy_inputs import CASES, FLOW, ROOT, archived, limits

PROOFS = [
    "toy",
    "weak",
    "shift",
    "standard",
    "missing",
    "free",
    "pooled",
    "plus",
    "tight",
    "band",
    "leak",
    "before",
    "keep",
]


def paths(r):
    for path in r["frontier"].values():
        v, f = path["vertices"], path["facets"]
        check(len(f) == len(v) and not Q(f[-1]["credit"]))
        for (a, b), (x, y) in zip(pairwise(v), pairwise(f), strict=True):
            lo, hi = Q(a[0]), Q(b[0])
            check(price(x, lo) == Q(a[1]) and lo <= hi)
            check(price(x, hi) == price(y, hi) == Q(b[1]))
        check(all(max(price(c, Q(j)) for c in f) == Q(z) for j, z, _ in v))


def audit_losses(level, n):
    q = level["losses"]
    tested = 0
    for bad in combinations(range(n), q):
        for side in level["amplitude"]["sides"].values():
            value = max(
                (Q(w["lower"]) for w in side["cover"] if set(w["ids"]).isdisjoint(bad)),
                default=Q(0),
            )
            check(value >= Q(side["lower"]))
        value = max(
            (
                Q(w["lower"])
                for w in level["curvature"]["cover"]
                if set(w["witness"][0]).isdisjoint(bad)
            ),
            default=Q(0),
        )
        check(value >= Q(level["curvature"]["lower"]))
        tested += 1
    return tested


def validate(results):
    def first(k):
        return results[k]["levels"][0]

    def model(k, weak=False):
        return first(k)["models"]["mixPNN" if weak else "mixPPP"]

    z = results["standard"]
    gen = z["generator"]
    check(gen["total"] == 36864 and gen["surviving"] == 64)
    check(first("toy")["amplitude"]["lower"] == "5" and first("shift")["amplitude"]["lower"] == "0")
    check(results["later"]["input"]["data"]["series"] == results["laterData"]["input"]["series"])
    for k in ("standard", "plus"):
        paths(results[k])
    for k in ("ten", "twelve", "free"):
        j = results[k]["input"]["jump"]
        check(
            query(z["frontier"], Q(1000 if j == "free" else j)) == Q(first(k)["amplitude"]["lower"])
        )
    check(first("old")["amplitude"]["lower"] == first("free")["amplitude"]["lower"])
    check(results["missing"]["levels"][1]["curvature"]["removed"] == [11])
    check(results["missing"]["levels"][1]["curvature"]["lower"] == "0")
    check(Q(results["pooled"]["levels"][2]["curvature"]["lower"]) > 0)
    for i, j, w in (("before", "after", False), ("keep", "lose", True)):
        check(model(i, w)["status"] == "refuted" and model(j, w)["status"] == "unresolved")
        check(Q(CASES[j][0]) - Q(CASES[i][0]) == Q(1, 10**5))
    masks = {}
    for k in ("missing", "tight", "pooled"):
        masks[k] = [audit_losses(item, 98) for item in results[k]["levels"]]
    source = json.loads((ROOT / "reports/hierarchy/source.json").read_text())
    used = 0
    for k in CASES:
        record = source["checks"][k]
        check(record["rational_lp"])
        for row, case in zip(results[k]["levels"], record["cases"], strict=True):
            check(row["amplitude"]["lower"] == case["lower"])
            check(row["amplitude"]["removed"] == case["removed"])
            check(row["curvature"]["removed"] == case["curvature_removed"])
            used += case["checked"]
    for item in (model("standard"), model("standard", True)):
        a, b = map(Q, (first("standard")[x]["lower"] for x in ("amplitude", "curvature")))
        c = Q(item["amplitude_cap"])
        r = Q(item["curvature_ratio"])
        w = Q(limits()["gain"]) * Q(item["norm"]) / 100
        check(c < a and 2 * r * b >= (1 + r**2) * w and 8 * PI**2 * c * r == w * 6000**2)
        check(2 * (r + Q(1, 10**23)) * b <= (1 + (r + Q(1, 10**23)) ** 2) * w)
    return {
        "masks": masks,
        "primal_checks": used,
        "calibration": {
            k: results[k]["calibration"][model(k)["amplitude_cap"]]["minimum"]
            for k in ("standard", "plus")
        },
        "breaks": {
            name: [str(CASES[i][0]), str(CASES[j][0])]
            for name, i, j in [("common_strong", "before", "after"), ("free_weak", "keep", "lose")]
        },
        "periods": {k: [model(k)["period_lower"], model(k, True)["period_lower"]] for k in CASES},
        "support": sorted(
            {i for p in z["frontier"].values() for w in p["facets"] for i in w["ids"]}
        ),
    }


def run(folder, lean=False):
    from .hierarchy_figure import figure

    for k, spec in archived().items():
        check(tomllib.loads((ROOT / f"examples/hierarchy/{k}.toml").read_text()) == spec)
    flow = workflow.run(FLOW)
    r = flow["results"]
    summary = validate(r)
    lab.write_file(folder / "hierarchy.json", lab.encode(flow))
    for name in archived():
        lab.write_file(folder / f"{name}.json", lab.encode(r[name]))
    lab.write_file(folder / "controls.json", lab.encode(summary))
    lab.write_file(folder / "frontier.svg", figure(r))
    for name in PROOFS:
        p = hierarchy_lean.certificate(r[name])
        lab.write_file(folder / f"{name}.lean", p)
        if lean:
            print(name, verify(p, theorem=THEOREM, also=hierarchy_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    run(args.folder, args.verify)
