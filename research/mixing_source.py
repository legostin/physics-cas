"""Rebuild the 98-window checks with the original, unmodified archive."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab
from physics_cas.dual_scale import minimize
from physics_cas.holdout_rows import Reading
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import TAU_HI, evaluate, field, observation, rounded

from .mixing_inputs import (
    CASES,
    ROOT,
    SUPPORT,
    WAVES,
    addition,
    load,
    readings,
    request,
    trial,
)
from .tone_source import HASH, SOURCE, read, select


class Baseline:
    """Two unconstrained Fourier terms. No connection to free fall."""

    terms = ((64, Q("7.8113"), Q("-13.7592")), (1800, Q("-17.4758"), Q("22.8202")))
    curvature = sum((abs(x) + abs(y)) * (TAU_HI / t) ** 2 for t, x, y in terms)

    def point(self, day):
        u = day - 58280
        y = Q("550.7993") + Q(".004318627") * u
        e = Q(0)
        for t, a, b in self.terms:
            q, r = field((a, b), u / t)
            y += q
            e += r
        return rounded(y, e)


def alternatives(data):
    groups = readings(data, 2, "both")["series"] | addition()["data"]["series"]
    records = [Reading.load(row) for group in groups.values() for row in group.values()]
    check(len(records) == 102)
    bounds = {}
    for p in (1, 2):
        lines = [
            (tuple(s * (t - 58280) ** j for j in range(p)), (), r.sigma, s * r.y - r.rounding)
            for r in records
            for s in (1, -1)
            for t in (r.l, r.r)
        ]
        f = minimize(lines, p)
        bounds["constant" if p == 1 else "line"] = str(f.scale)
    free = Baseline()
    margin = min(Q(observation(free, r, Q("1.8"), None, Q(".001"))["all"]) for r in records)
    check(margin > 0)
    return bounds | {"count": len(records), "fourier_gate": "9/5", "fourier_margin": str(margin)}


def audit(data):
    for key in CASES:
        check(load(key) == request(data, key))
    stats = {}
    for name, value in WAVES.items():
        k = value.split()[-1]
        spec = trial(name)
        check(spec == load(name))
        r = evaluate(spec | {"data": readings(data, k, "both")})
        tests = [row for group in r["rows"].values() for row in group.values()]
        check(len(tests) == 98 and r["status"] in ("some", "all"))
        stats[name] = {
            "gate": k,
            "status": r["status"],
            "counts": dict(Counter(v["status"] for v in tests)),
            "minimum": {tag: str(min(Q(v[tag]) for v in tests)) for tag in ("some", "all")},
            "partial": [i for i, row in enumerate(tests) if row["status"] != "all"],
        }
    return {
        "source": SOURCE,
        "sha256": HASH,
        "total": 98,
        "ptb": len(data),
        "contrasts": SUPPORT,
        "trials": stats,
        "alternatives": alternatives(data),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    p.add_argument("--compare", action="store_true")
    args = p.parse_args()
    record = lab.encode(audit(select(read(args.archive), multiple=1)))
    if args.compare:
        check(record == (ROOT / "reports/mixing/source.json").read_text())
        print("SOURCE_CHECKED")
    lab.write_file(args.folder / "source.json", record)
