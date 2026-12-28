"""Recheck the common source windows for a continuum of initial states."""

import argparse
import hashlib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import evolve, lab, segment
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import check
from physics_cas.segment_family import family

from .evolve_inputs import OUT as PRIOR
from .predict_inputs import load
from .predict_inputs import source as rebuild
from .predict_source import observations
from .segment_inputs import MODELS, OUT, line
from .tone_source import HASH, SOURCE, read, select


def digest(z):
    return hashlib.sha256(lab.encode(z["input"]).encode()).hexdigest()


def assess(z, table):
    f = family(z)
    margins = []
    for w in f.waves[:2]:
        bounds = []
        for t, l, h, a, b, g, k in table:
            check(w.reference - f.horizon <= l <= t <= h <= w.reference + f.horizon)
            s = evolve.trace(w, l, h, Q("0.001"), f.all_error)
            bounds.append((min(s.lo - a, b - s.hi), g, k))
        margin, g, k = min(bounds)
        check(margin >= 0)
        margins.append({"active": [g, k], "lower": str(margin)})
    return {
        "input_sha256": digest(z),
        "endpoints": margins,
        "margin": str(min(Q(v["lower"]) for v in margins)),
    }


def run(archive, folder, compare):
    raw = select(read(archive), multiple=1)
    check(len(raw) == 94 and load("order_base") == rebuild(raw, "order")[0])
    table = compile_rows(observations(raw, "all", 102))
    check(len(table) == 102)
    trials = {}
    for k, key in MODELS.items():
        parent = evolve.replay(PRIOR / f"{key}Clocks.json")
        z = segment.generate(parent, line(key))
        check(z["status"] == "covered")
        trials[k] = assess(z, table)
    data = lab.encode(
        {"records": len(table), "gate": 2, "archive": SOURCE, "sha256": HASH, "families": trials}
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
