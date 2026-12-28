"""Re-derive the one-sided input and check every proposed wave on the original clocks."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, predict
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import evaluate

from .hierarchy_inputs import readings
from .mixing_inputs import addition, trial
from .predict_inputs import CASES, OUT, REFERENCE, SUPPORT, WITNESSES, load, source
from .tone_source import HASH, SOURCE, read, select


def candidate(name, report, origin):
    T, _, _ = WITNESSES[name]
    shape = report["input"]["witness"]["shape"]
    result = trial("a")
    result["law"]["period"] = T
    result["wave"] = shape | {
        "reference": str(REFERENCE + Q(shape["reference"])),
        "offset": str(Q(report["source"]["level"]) + origin),
    }
    return result


def center(series):
    return {
        g: {
            k: [str((Q(l) + Q(h)) / 2)] * 2 + [y, u, *rest]
            for k, (l, h, y, u, *rest) in rows.items()
        }
        for g, rows in series.items()
    }


def observations(raw, mode, n):
    data = readings(raw, 2, "both")
    table = data["series"]
    if n == 94:
        table = {"Sr1": table["Sr1"]}
    if n > 98:
        table |= addition()["data"]["series"]
        if n == 101:
            table.pop("Srnew")
    check(sum(map(len, table.values())) == n)
    return data | {"series": center(table) if mode == "center" else table}


def audit(raw):
    check(len(raw) == 94)
    for name in CASES:
        check(load(name + "_base") == source(raw, name)[0])
    stats = {}
    for name, (_, mode, n) in WITNESSES.items():
        d, origin = source(raw, name)
        check(d == load(name + "_base"))
        report = predict.study(d | load(name + "_wave"))
        check(report["status"] == "counterexample")
        m = candidate(name, report, origin)
        data = observations(raw, mode, n)
        check(
            "scale" not in data
            or not any(z[-1] is True for g in data["series"].values() for z in g.values())
        )
        r = evaluate(m | {"data": data, "tolerance": "1/10000"})
        rows = [v for group in r["rows"].values() for v in group.values()]
        test = "some" if mode == "some" else "all"
        minimum = min(Q(row[test]) for row in rows)
        check(r["status"] in (test, "all") and minimum > 0)
        check(len(rows) == n)
        result = {
            "model": m,
            "counts": dict(Counter(row["status"] for row in rows)),
            "energy": r["energy"],
            "minimum": str(minimum),
            "sampling": mode,
        }
        if n < 102:
            more = evaluate(m | {"data": observations(raw, mode, 102), "tolerance": "1/10000"})
            last = more["rows"]["Srnew"]["laserTwo"]
            check(more["status"] == last["status"] == "refuted")
            result["late_gap"] = last["gap"]
        stats[name] = result
    return {"archive": SOURCE, "sha256": HASH, "support": SUPPORT, "trials": stats}


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    p.add_argument("--compare", action="store_true")
    args = p.parse_args()
    doc = lab.encode(audit(select(read(args.archive), multiple=1)))
    if args.compare:
        check(doc == (OUT / "source.json").read_text())
        print("SOURCE_CHECKED")
    lab.write_file(args.folder / "source.json", doc)
