"""Rebuild the PTB archive check on both sides of each ambiguity."""

import argparse
from pathlib import Path

from physics_cas import lab, workflow
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import check
from physics_cas.saddle_bounds import model_view

from .predict_inputs import load, source
from .predict_source import observations
from .saddle_inputs import FLOW, OUT
from .segment_source import assess
from .tone_source import HASH, SOURCE, read, select

TRIALS = ("highMinus", "highPlus", "upper", "lower")


def views(results):
    for k in TRIALS:
        r = results[k]
        for label in r["witness"]["charts"] if "witness" in r else ["s00"]:
            trial = r["trials"][label]
            check(trial["status"] == "covered")
            yield (
                k,
                label,
                model_view(r["common"], trial)
                | {"input": {"model": r["input"], "shift": trial["shift"]}},
            )


def run(archive, folder, compare):
    raw = select(read(archive), multiple=1)
    check(len(raw) == 94 and load("order_base") == source(raw, "order")[0])
    table = compile_rows(observations(raw, "all", 102))
    check(len(table) == 102)
    results = workflow.run(FLOW)["results"]
    out = {k: {} for k in TRIALS}
    for k, label, r in views(results):
        out[k][label] = assess(r, table)
    data = lab.encode(
        {"records": 102, "gate": 2, "archive": SOURCE, "sha256": HASH, "families": out}
    )
    if compare:
        check(data == (OUT / "source.json").read_text())
        print("SOURCE_CHECKED")
    lab.write_file(folder / "source.json", data)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    p.add_argument("--compare", action="store_true")
    a = p.parse_args()
    run(a.archive, a.folder, a.compare)
