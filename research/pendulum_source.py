"""Compare all frozen trials with the two time blocks. Keep the raw PTB rows local."""

import argparse
import hashlib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import evolve, lab, workflow
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import check
from physics_cas.pendulum_wave import Wave

from .pendulum_inputs import FLOW, OUT, SPLIT
from .predict_inputs import load, source
from .predict_source import observations
from .tone_source import HASH, SOURCE, read, select


def digest(report):
    return hashlib.sha256(lab.encode(report["input"]).encode()).hexdigest()


def assess(rows, z):
    o = z["orbit"]
    w = Wave.load(o["reference"])
    T = Q(z["input"]["horizon"])
    errors = []
    for t, l, h, a, b, _, _ in rows:
        check(w.reference - T <= l <= t <= h <= w.reference + T)
        r = evolve.trace(w, l, h, Q(1, 1000), Q(o["total_error"]))
        floor = w.offset + min((s - w.reference) * w.drift for s in (l, h)) - Q(o["max_signal"])
        errors.append(
            (min(r.lo - a, b - r.hi), min(r.a - a, b - r.b), max(a - r.hi, r.lo - b), floor - b)
        )
    inner, outer, disjoint, excess = zip(*errors, strict=True)
    check(all(a <= b for a, b in zip(inner, outer, strict=True)))
    return {
        "count": len(rows),
        "inside": sum(u >= 0 for u in inner),
        "violated": sum(v < 0 for v in outer),
        "separated": sum(x > 0 for x in disjoint),
        "margin": [str(min(inner)), str(min(outer))],
        "min_phase_excess": str(min(excess)),
    }


def audit(raw, results):
    check(len(raw) == 94 and load("order_base") == source(raw, "order")[0])
    series = observations(raw, "all", 102)
    table = compile_rows(series)
    old = compile_rows(observations(raw, "all", 94))
    new = [r for r in table if r[-2] != "Sr1"]
    check(len(table) == 102 and len(new) == 8 and len(old) == 94)
    check(old == [r for r in table if r[-2] == "Sr1"])
    check(max(r[2] for r in old) < min(r[1] for r in new))
    check(
        "scale" not in series
        or not any(r[-1] is True for g in series["series"].values() for r in g.values())
    )
    trials = {}
    for k, (n, _) in SPLIT.items():
        z = results[k]
        trials[k] = {
            "input_sha256": digest(z),
            "training": int(n),
            "early": assess(old, z),
            "late": assess(new, z),
        }
    return {"archive": SOURCE, "sha256": HASH, "records": 102, "gate": 2, "trials": trials}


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
