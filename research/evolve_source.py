"""Rebuild the full source tests without redistributing the CC BY-ND archive."""

import argparse
import hashlib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import evolve, lab, workflow
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave

from .evolve_inputs import COMPARE, FLOW, NAMES, OUT
from .predict_inputs import load
from .predict_inputs import source as rebuild
from .predict_source import observations
from .tone_source import HASH, SOURCE, read, select


def assess(data, report):
    run = report["orbit"]
    w = Wave.load(run["reference"])
    err = Q(run["total_error"])
    horizon = Q(report["input"]["horizon"])
    inner = []
    outer = []
    mid = []
    fail = 0
    for t, l, h, a, b, g, k in data:
        check(w.reference - horizon <= l <= t <= h <= w.reference + horizon)
        z = evolve.trace(w, l, h, Q("0.001"), err)
        v = w.point(t).expand(err)
        inner.append((min(z.lo - a, b - z.hi), g, k))
        outer.append((min(z.a - a, b - z.b), g, k))
        mid.append((min(v.low - a, b - v.high), g, k))
        fail += v.low > b or v.high < a
    lo, i, j = min(inner)
    hi, u, v = min(outer)
    check(lo <= hi)
    digest = hashlib.sha256(lab.encode(report["input"]).encode()).hexdigest()
    return {
        "count": len(data),
        "input_sha256": digest,
        "pass_all": sum(d >= 0 for d, _, _ in inner),
        "fail_all": sum(d < 0 for d, _, _ in outer),
        "fail_center": fail,
        "pass_center": sum(d >= 0 for d, _, _ in mid),
        "margin": [str(lo), str(hi)],
        "active": [[i, j], [u, v]],
        "center_margin": str(min(mid)[0]),
    }


def audit(raw, results):
    check(len(raw) == 94 and load("order_base") == rebuild(raw, "order")[0])
    table = compile_rows(observations(raw, "all", 102))
    check(len(table) == 102)
    rows = {k: assess(table, results[k]) for k in NAMES}
    for key in (*COMPARE, "outside"):
        check(rows[key]["pass_all"] == 102)
    for key in ("up", "down", "center"):
        check(Q(rows[key]["margin"][1]) < 0)
    check(rows["center"]["pass_center"] == 102)
    return {"archive": SOURCE, "sha256": HASH, "records": 102, "gate": 2, "trials": rows}


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    p.add_argument("--compare", action="store_true")
    a = p.parse_args()
    r = workflow.run(FLOW)["results"]
    z = lab.encode(audit(select(read(a.archive), multiple=1), r))
    if a.compare:
        check(z == (OUT / "source.json").read_text())
        print("SOURCE_CHECKED")
    lab.write_file(a.folder / "source.json", z)
