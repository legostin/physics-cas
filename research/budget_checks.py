"""Check certificates without raw clock data and recompute the geometric catalogue independently."""

import argparse
import json
import tomllib
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from physics_cas import budget, budget_lean, lab, workflow
from physics_cas.budget_fit import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .budget_figure import figure
from .budget_inputs import (
    CASES,
    CHECKS,
    COARSE,
    GRAVITY,
    RESPONSE,
    ROOT,
    ROUNDED,
    UNIT,
    archived,
)
from .mirror_controls import independent
from .tone_source import HASH, SOURCE

PROOFS = ("toy", "tight", "middle", "diagonal", "mild", "split", "pure", "spare")


def response_table():
    values = []
    for n, V, Y, L, C in independent([1, 2, 3]):
        if V and Y and L and C:
            endpoints = [Q(abs((100 - w) * Y + w * L), 100 * n) for w in (22, 23, 24)]
            values.append((endpoints[1], max(endpoints)))
    check(len(values) == 2266 and max(v for _, v in values) == 4)
    return values


def minimum(x):
    return Q(x) / (4 * UNIT * RESPONSE)


def controls(r, meta):
    check(
        meta["doi"] == SOURCE and meta["sha256"] == HASH and meta["checks"].keys() == CHECKS.keys()
    )
    check(meta["cases"].keys() == CASES.keys())
    for k, row in meta["cases"].items():
        check(row["rows"] == 94 and row["multiplier"] == CASES[k])
        for q, (level, raw) in enumerate(zip(r[k]["levels"], row["levels"], strict=True)):
            check(level["lower"] == raw["lower"] and raw["tested"] == comb(94, q))
            check(
                0 <= raw["zero"] <= raw["tested"] and (Q(level["lower"]) == 0) == (raw["zero"] > 0)
            )
            check(row["positive"] >= r[k]["positive"])
    standard = meta["cases"]["standard"]["levels"]
    check(standard[1]["removed"] == [11] and standard[1]["zero"] == 1 and standard[2]["zero"] == 93)
    check([Q(s[0]) for s in meta["scan"]] == [Q(i, 40) for i in range(68, 89)])
    for j in range(1, 4):
        values = [Q(s[j]) for s in meta["scan"]]
        check(sorted(values, reverse=True) == values)
        for row in meta["scan"]:
            check(Q(row[j]) >= 0 and (j == 1 or Q(row[j - 1]) >= Q(row[j])))
            for k, m in CASES.items():
                if Q(row[0]) == Q(m):
                    check(row[j] == r[k]["levels"][j - 1]["lower"])
    check(all(Q(s["lower"]) == 2 for s in r["toy"]["levels"]))
    table = response_table()
    for label in ("catalog", "catalogTwo"):
        merged = r[label]
        low = Q(merged["levels"][-1]["normalized"])
        for f, counts in merged["projection"]["fractions"].items():
            for j, key in enumerate(("nominal", "box")):
                check(sum(Q(f) * UNIT * row[j] < low for row in table) == counts[key])
    z = minimum(standard[0]["lower"])
    ratios = {}
    for k in ("diagonal", "pure"):
        y = z * (4 if k == "pure" else 1) * 100
        ratio = Q(r[k]["test"]["ratio_lower"])
        h = ratio + Q(1, 10**24)
        check((ratio + 1 / ratio) / 2 <= y < (h + 1 / h) / 2)
        ratios[k] = str(ratio)
    return {
        "unit_upper": str(UNIT),
        "sensitivity": {
            key: {
                "gain": str(g),
                "mild": budget.restrict(
                    z * 4, {"gain": str(g), "fraction": "1/100", "norm": 4, "ratio": 8}
                ),
                "pure": budget.restrict(
                    z * 4, {"gain": str(g), "fraction": "1/100", "norm": 1, "ratio": 32}
                ),
            }
            for key, g in (
                ("SI", UNIT),
                ("lower_G", UNIT * (1 - Q("1.5e-15") / GRAVITY)),
                ("upper_G", UNIT * (1 + Q("1.5e-15") / GRAVITY)),
                ("rounded", ROUNDED),
                ("coarse", COARSE),
                ("density03", 3 * UNIT / 4),
                ("density05", 5 * UNIT / 4),
            )
        },
        "response": str(RESPONSE),
        "fraction_lower": {
            k: [str(minimum(t["lower"])) for t in row["levels"]]
            for k, row in (meta["cases"] | meta["checks"]).items()
        },
        "ratio_lower": ratios,
        "cover_sizes": {k: [len(t["cover"]) for t in r[k]["levels"]] for k in CASES},
    }


def generate(folder, lean):
    for k, v in archived().items():
        check(tomllib.loads((ROOT / f"examples/budget/{k}.toml").read_text()) == v)
    flow = workflow.run(ROOT / "examples/workflow/budget.toml")
    lab.write_file(folder / "budget.json", lab.encode(flow))
    results = flow["results"]
    for k, v in results.items():
        if k != "models":
            lab.write_file(folder / f"{k}.json", lab.encode(v))
    meta = json.loads((ROOT / "reports/budget/source.json").read_text())
    extra = controls(results, meta)
    lab.write_file(folder / "controls.json", lab.encode(extra))
    lab.write_file(folder / "limits.svg", figure(meta))
    for key in PROOFS:
        src = budget_lean.certificate(results[key])
        lab.write_file(folder / f"{key}.lean", src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=budget_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
