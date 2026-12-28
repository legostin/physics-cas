"""Full two-sided scan. Keep only derived thresholds and supporting row IDs."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, virial, workflow
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import Row, check

from .predict_inputs import load, source
from .predict_source import observations
from .tone_source import HASH, SOURCE, read, select
from .virial_inputs import FLOW, OUT


def all_rows(raw, k):
    src = observations(raw, "all", 102)
    check("scale" not in src)
    table = compile_rows(src | {"multiplier": str(k)})
    rows = []
    keys = []
    for t, l, h, a, b, g, name in table:
        for value, sign in [(a, 1), (b, -1)]:
            rows.append(Row(t, (h - l) / 2, value, sign, "common"))
            keys.append((g, name))
    check(len(set(keys)) == 102)
    return rows, keys


def support(row, table, other, keys):
    active = row["rows"]

    def test(data, f):
        a, b, c = [data[i] for i in active]
        return b.side * (b.y - (1 - f) * a.y - f * c.y)

    trigger = Q(row["trigger"])
    cut = []
    for w in map(Q, row["weight"]):
        x, y = [test(r, w) for r in (table, other)]
        check(x > trigger and x > y)
        cut.append(2 + (x - trigger) / (x - y))
    return {
        "ids": [list(keys[i]) for i in active],
        "sign": row["sign"],
        "minimum": row["minimum"],
        "critical_multiplier": str(min(cut)),
    }


def scan(raw, reports):
    check(len(raw) == 94 and load("order_base") == source(raw, "order")[0])
    table, keys = all_rows(raw, 2)
    other, labels = all_rows(raw, 3)
    check(keys == labels)
    data = {"contrasts": [r.record() for r in table]}
    out = {}
    for k in ("negative", "positive", "strip", "mirror", "mean", "reverse", "wide", "weak"):
        p = reports[k]
        a = virial.study(p["input"] | {"data": data})["plan"]
        check(a["forced"] == len(a["strongest"]))
        active = [support(row, table, other, keys) for row in a["strongest"]]
        if active:
            check(a["strongest"][0]["minimum"] == p["plan"]["strongest"][0]["minimum"])
            coeff = p["charges"]
            # Independently replay just below the limiting multiplier and at it.
            threshold = max(Q(m["critical_multiplier"]) for m in active)
            for v, n in ((threshold - Q(1, 10**6), 1), (threshold, 0)):
                data_at = all_rows(raw, v)[0]
                plan = virial.search(
                    data_at, p["guard"], p["direction"], coeff, p["input"]["exposure"], None
                )
                check(plan["forced"] == n)
        check(all([x[1] for x in s["ids"][:2]] == ["r009", "r011"] for s in active))
        out[k] = {"turns": a["turns"], "forced": a["forced"], "supports": active}
    check(out["strip"]["forced"] == 2 and out["mean"]["forced"] == 1 and out["weak"]["forced"] == 0)
    return {"archive": SOURCE, "sha256": HASH, "records": 102, "multiplier": 2, "cases": out}


def run(archive, folder, compare):
    raw = select(read(archive), multiple=1)
    data = lab.encode(scan(raw, workflow.run(FLOW)["results"]))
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
