"""Recreate 073 from the original PTB archive and cross-check every single and double omission."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path

from physics_cas import budget, lab
from physics_cas.budget_fit import check, collect, observations, rank, robust

from .budget_inputs import CASES, CHECKS, ROOT, archived, local, summary
from .campaign_inputs import write
from .tone_source import HASH, SOURCE, read, select


def losses(records, n, q):
    # Independent scan over all binomial(n,q) deletion sets.
    cuts = [(set(row["witness"][0]), Q(row["lower"])) for row in records]
    scores = [
        next((v for src, v in cuts if src.isdisjoint(bad)), Q(0))
        for bad in combinations(range(n), q)
    ]
    check(len(scores) == comb(n, q))
    return min(scores), scores.count(min(scores)), scores.count(0)


def extract(data, k, *, jitter="0.05", **options):
    raw = select(data, multiple=1, **options)
    rows = observations([list(map(str, row)) for row in raw], Q(k), Q(jitter))
    records = rank(collect(rows))
    n = len(rows)
    used = []
    stats = {"rows": n, "positive": len(records), "jitter": jitter, "multiplier": k, "levels": []}
    for q in range(3):
        v, bad, cert = robust(records, q)
        low, ties, none = losses(records, n, q)
        check(low == v)
        for t in cert:
            w = t["witness"]
            if w not in used:
                used.append(w)
            ids, sign, *values = w
            x, y, z = [[sign * raw[i][1], raw[i][2]] for i in ids]
            for i, o in enumerate((x, z)):
                check(Q(values[i]) == y[0] - o[0] - Q(k) * (y[1] + o[1]))
            origin = raw[ids[0]][3]
            for j, i in enumerate(ids):
                check(Q(values[2 + 2 * j]) == raw[i][3] - origin)
                check(Q(values[3 + 2 * j]) == raw[i][4] - origin + 2 * Q(jitter))
        stats["levels"].append(
            {"lower": str(v), "removed": bad, "ties": ties, "zero": none, "tested": comb(n, q)}
        )
    reduced = summary(used)
    levels = budget.study(reduced)["levels"]
    check([r["lower"] for r in stats["levels"]] == [r["lower"] for r in levels])
    return reduced, stats


def compile_source(path):
    data = read(path)
    meta = {"sha256": HASH, "doi": SOURCE, "cases": {}, "checks": {}, "scan": []}
    inputs = local()
    for name, k in CASES.items():
        inputs[name], meta["cases"][name] = extract(data, k)
    inputs["single"] = dict(inputs["standard"], losses=0)
    for name, options in CHECKS.items():
        _, meta["checks"][name] = extract(data, 2, **options)
    raw = select(data, multiple=1)
    check(len(raw) == 94)
    rows = [list(map(str, row)) for row in raw]
    for j in range(68, 89):
        k = Q(j, 40)
        r = budget.study({"readings": rows, "jitter": "0.05", "multiplier": str(k), "losses": 2})
        meta["scan"].append([str(k), *[t["lower"] for t in r["levels"]]])
    return inputs, meta


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    inputs, meta = compile_source(args.archive)
    output = ROOT / "reports/budget/source.json"
    if args.write:
        folder = ROOT / "examples/budget"
        folder.mkdir(parents=True, exist_ok=True)
        write(folder, lambda: inputs)
        lab.write_file(output, lab.encode(meta))
    check(inputs == archived() and meta == json.loads(output.read_text()))
    print("SOURCE_CHECKED", HASH, {k: v["positive"] for k, v in meta["cases"].items()})


if __name__ == "__main__":
    main()
