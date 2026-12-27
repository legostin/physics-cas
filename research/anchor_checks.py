"""Validate the linked workflow and independently audit the geometry and trial models."""

import argparse
import json
import tomllib
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from physics_cas import anchor_lean, lab, workflow
from physics_cas.anchor_geometry import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .anchor_controls import controls
from .anchor_forecast import evaluate, forecast
from .anchor_inputs import (
    ARTICLE,
    CASES,
    DECADE,
    DIGEST,
    FLOW,
    PROVIDERS,
    ROOT,
    TRIAL,
    archived,
)
from .tone_source import HASH, SOURCE

PROOFS = ("toy", "hit", "survey", "escape", "standard", "tight", "middle", "limited", "distant")


def validate(r, source):
    m = source["mission"]
    check(
        m["sha256"] == DIGEST
        and m["doi"] == ARTICLE
        and m["segments"] == 19
        and m["orbits"] == 1362
    )
    check(source["ptb"] == {"doi": SOURCE, "sha256": HASH})
    check(source["trial"]["model"] == TRIAL and source["decade"]["model"] == DECADE)
    check(source["cases"].keys() == CASES.keys())
    for name, k in CASES.items():
        row = source["cases"][name]
        check(row["rows"] == 94 and row["multiplier"] == k)
        for q, c in enumerate(row["checks"]):
            check(c["tested"] == comb(94, q) and 0 <= c["zero"] <= c["tested"])
            check((c["zero"] > 0) == (Q(c["lower"]) == 0))
        for level in r[name]["clock"]["levels"]:
            check(row["checks"][level["losses"]]["lower"] == level["lower"])
    check(source["cases"]["standard"]["checks"][1]["zero"] == 1)
    s = r["standard"]["input"]
    for label, (_, _, cap) in s["segments"].items():
        check(Q(cap) == max(Q(r[k]["input"]["segments"][label][2]) for k in PROVIDERS[1:]))
    check(s["segments"].keys() == m["date_offset_days"].keys())
    for key in ("spare", "tight", "standard", "limited", "distant", "broader"):
        check(r[key]["input"]["segments"] == s["segments"])
    check(r["spare"]["clock"]["levels"][1]["removed"] == [11])
    check(r["limited"]["test"]["levels"][0]["tests"][0]["anchor_reject"] is False)
    check(r["standard"]["test"]["levels"][0]["tests"][0]["anchor_reject"] is True)


def run(folder, lean=False):
    from .anchor_figure import figure

    models = archived()
    for k, row in models.items():
        check(tomllib.loads((ROOT / f"examples/anchor/{k}.toml").read_text()) == row)
    flow = workflow.run(FLOW)
    r = flow["results"]
    check(models["survey"] == r["survey"]["input"])
    source = json.loads((ROOT / "reports/anchor/source.json").read_text())
    validate(r, source)
    extra = controls(models, r, source)
    trial = forecast()
    check(
        evaluate(trial, tomllib.loads((ROOT / "examples/anchor/synthetic.toml").read_text()))[
            "consistent"
        ]
        == ["long"]
    )
    lab.write_file(folder / "anchor.json", lab.encode(flow))
    for name, val in r.items():
        if name != "families":
            lab.write_file(folder / f"{name}.json", lab.encode(val))
    lab.write_file(folder / "forecast.json", lab.encode(trial))
    lab.write_file(folder / "controls.json", lab.encode(extra))
    lab.write_file(folder / "transfer.svg", figure(r, extra, trial))
    for k in PROOFS:
        proof = anchor_lean.certificate(r[k])
        lab.write_file(folder / f"{k}.lean", proof)
        if lean:
            print(k, verify(proof, theorem=THEOREM, also=anchor_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
