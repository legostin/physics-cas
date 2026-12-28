"""Reconstruct exact contrasts from PTB clock measurements without shipping raw rows."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import hierarchy as api
from physics_cas import lab
from physics_cas.dual_scale import minimize
from physics_cas.hierarchy_fit import check

from .budget_source import losses
from .hierarchy_inputs import CASES, ROOT, raw
from .inputs_toml import write
from .tone_source import HASH, SOURCE, read, select


def shrink(report, cuts, ranks):
    indices = set()
    curvature = []

    def keep(w):
        indices.update(i for i, _ in w["support"])

    # Preserve the minimizing mask as well as the numerical lower bound.
    # A minimal proof of a zero lower bound by itself has no active triples.
    def retain(bad):
        for record in ranks:
            w = record["witness"]
            if bad.isdisjoint(w[0]):
                if w not in curvature:
                    curvature.append(w)
                if len(bad) < report["input"].get("losses", 0):
                    for i in w[0]:
                        retain(bad | {i})
                return

    retain(set())
    for item in report["levels"]:
        for side in item["amplitude"]["sides"].values():
            for w in side["cover"]:
                keep(w)
        for case in item["curvature"]["cover"]:
            if case["witness"] not in curvature:
                curvature.append(case["witness"])
    for test in report.get("calibration", {}).values():
        for side in test["sides"].values():
            for step in side["steps"]:
                keep(step)
    for path in report.get("frontier", {}).values():
        for w in path["facets"]:
            keep(w)
    return {"pairs": [cuts[k].record() for k in sorted(indices)], "contrasts": curvature}


def independently(rows, bad, limit):
    """Original row LP for tied or free zeroes. For finite jumps use signed pairs."""
    ok = [v for i, v in enumerate(rows) if i not in bad]
    jumps = limit not in (0, "free")
    groups = sorted({v[5] for v in ok}) if limit == "free" else ["common"]
    answers = []
    for sign in (-1, 1):
        lines = []
        if jumps:
            for _, l, h, y, _, g, _ in ok:
                for _, p, q, _, z, k, _ in ok:
                    shift = Q(0) if g == k else Q(limit)
                    lines.append(((), (h - p if sign == 1 else q - l,), Q(2), y - z - shift))
        else:
            for _, l, h, y, z, g, _ in ok:
                i = groups.index(g) if limit == "free" else 0
                vec = tuple(Q(j == i) for j in range(len(groups)))
                lines.append((vec, (h if sign == 1 else -l,), Q(1), y))
                lines.append((tuple(-v for v in vec), (-l if sign == 1 else h,), Q(1), -z))
        answers.append(minimize(lines, 0 if jumps else len(groups)).scale)
    return min(answers)


def checks(r, src):
    # Independent feasibility verification of all stored primal upper witnesses.
    rows, _, ranks = api.data(r["input"]["data"])

    def test(drift, offsets, amp, jump, bad=()):
        b = Q(drift)
        c = {k: Q(x) for k, x in offsets.items()}
        if jump != "free":
            check(max(c.values()) - min(c.values()) <= Q(jump))
        count = 0
        for i, (_, l, h, y, z, g, _) in enumerate(rows):
            if i not in bad:
                check(c[g] + max(l * b, h * b) + amp >= y and c[g] + min(l * b, h * b) - amp <= z)
                count += 1
        return count

    out = []
    for initial, compact in zip(r["levels"], src["levels"], strict=True):
        check(initial["models"] == compact["models"])
        for key in ("amplitude", "curvature"):
            check(initial[key]["lower"] == compact[key]["lower"])
            check(initial[key]["removed"] == compact[key]["removed"])
        bound, ties, zero = losses(ranks, len(rows), initial["losses"])
        check(bound == Q(initial["curvature"]["lower"]))
        a = initial["amplitude"]
        check(independently(rows, a["removed"], r["input"]["jump"]) == Q(a["lower"]))
        count = test(a["drift"], a["offsets"], Q(a["lower"]), r["input"]["jump"], a["removed"])
        out.append(
            {
                "removed": a["removed"],
                "checked": count,
                "slope": a["drift"],
                "lower": a["lower"],
                "curvature_removed": initial["curvature"]["removed"],
                "ties": ties,
                "zero": zero,
            }
        )
    total = 0
    for side, path in r.get("frontier", {}).items():

        def lines(f):
            return [(v["original_gap"], v["credit"]) for v in f["facets"]]

        check(lines(path) == lines(src["frontier"][side]))
        for j, z, b in path["vertices"]:
            api.fit.offsets(rows, Q(b), Q(z), Q(j))
    for cap, t in r["calibration"].items():
        w = src["calibration"][cap]
        check(t["status"] == w["status"] and t.get("minimum") == w.get("minimum"))
        if t["status"] == "attained":
            total += test(t["drift"], t["offsets"], Q(cap), t["minimum"])
    return {"cases": out, "checked_at_jump": total, "rational_lp": True}


def reduce(path):
    samples = select(read(path), multiple=1)
    check(len(samples) == 94)
    compressed = {}
    info = {"ptb": SOURCE, "sha256": HASH, "after": "reports/holdout/source.json", "checks": {}}
    for label, p in raw(samples).items():
        whole = api.study(p)
        _, cuts, ranks = api.data(p["data"])
        case = p | {"data": shrink(whole, cuts, ranks)}
        reduced = api.study(case)
        info["checks"][label] = checks(whole, reduced)
        compressed[label] = {k: v for k, v in case.items() if k != "geometry"}
    return compressed, info


def verify(path, out):
    smaller, records = reduce(path)
    write(out, smaller)
    lab.write_file(out / "source.json", lab.encode(records))
    for k in CASES:
        check(
            (out / f"{k}.toml").read_bytes() == (ROOT / f"examples/hierarchy/{k}.toml").read_bytes()
        )
    check(
        (out / "source.json").read_bytes() == (ROOT / "reports/hierarchy/source.json").read_bytes()
    )
    print("SOURCES_REPRODUCED")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    verify(args.archive, args.out)
