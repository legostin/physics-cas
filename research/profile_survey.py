"""Study 034. Exact per-galaxy witnesses and matched held-out diagnostics."""

import argparse
import itertools
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from statistics import median

from physics_cas import lab
from physics_cas.profile_models import check, read
from physics_cas.profile_search import model, passed

from .profile_inputs import ROOT, catalog, galaxy

SHAPES = ["zero", 1, 2, 3, "rising"]
SCENARIOS = {
    "free": {},
    "fixed": {"fixed": True},
    "central": {"fixed": True, "nominal": True},
    "inner": {"inner": True, "shape": [2, 3]},
    "radial1": {"radial": Q("0.01"), "shape": [2, 3]},
    "radial5": {"radial": Q("0.05"), "shape": [2, 3]},
    "hidden": {"hidden": True, "shape": [2, 3, "rising"]},
}


def record(group, old=None):
    result = {}
    for label, options in SCENARIOS.items():
        spec = read(galaxy(group, **options))
        entries = {}
        for shape in spec.shapes:
            saved = None if old is None else old[label][str(shape)]
            check(old is None or isinstance(saved, dict))
            entries[str(shape)] = model(spec, shape, saved, details=False)
        result[label] = entries
    return result


def speed(y, r):
    # Floor in millionths of km/s, only for display. Overlap is checked before rounding.
    return Q(isqrt(int(max(0, Q(y)) * 10**12 / r)), 10**6)


def decimal(x):
    return f"{float(x):.6f}"


def summarize(results, groups):
    counts = {}
    for label in SCENARIOS:
        samples = [r[label] for r in results.values()]
        counts[label] = {k: sum(s[k]["active"] for s in samples) for k in samples[0]}
    free = [r["free"] for r in results.values()]
    slack = {
        t: {k: sum(passed(r[k]["train"], Q(t)) for r in free) for k in free[0]}
        for t in ("0.01", "0.05", "0.1")
    }
    gap = []
    held = {k: {} for k in counts["hidden"]}
    for name, result in results.items():
        train = result["free"]

        def score(s, train=train):
            return Q(train[str(s)]["train"]["value"])

        check(all(score(a) >= score(b) for a, b in itertools.pairwise(SHAPES)))
        if score(2) > 0 and score(3) == 0:
            gap.append(name)
        for k in ("2", "3"):
            check(result["inner"][k]["active"] == train[k]["active"])
            check(
                train[k]["active"]
                <= result["radial1"][k]["active"]
                <= result["radial5"][k]["active"]
            )
        for k, h in result["hidden"].items():
            check(h["joint"]["value"] == train[k]["train"]["value"])
            if not h["active"]:
                continue
            (pred,) = h["predictions"]
            check(h["compatible"] == pred["overlap"])
            r = next(row[0] for row in groups[name][2] if row[1] == pred["name"])
            a, b, l, u = (speed(y, r) for y in [*pred["range"], *pred["observed"]])
            held[k][name] = (
                pred["overlap"],
                2 * (b - a) / (l + u),
                [decimal(v) for v in (a, b, l, u)],
            )
    common = sorted(set.intersection(*(set(v) for v in held.values())))

    def stats(entries, keys):
        return {
            "available": len(keys),
            "overlap": sum(entries[n][0] for n in keys),
            "median_relative_width": decimal(median(entries[n][1] for n in keys)),
        }

    tests = {
        k: {
            "all": stats(e, list(e)),
            "matched": stats(e, common),
            "misses_kms": {n: v[2] for n, v in e.items() if not v[0]},
        }
        for k, e in held.items()
    }
    return {
        "galaxies": len(results),
        "rows": sum(len(g[2]) for g in groups.values()),
        "counts": counts,
        "extra": slack,
        "pass3_fail2": gap,
        "also_fail2_radial5": [n for n in gap if not results[n]["radial5"]["2"]["active"]],
        "held_out": tests,
    }


def compute(path, audit=False):
    groups = catalog()
    dest = path / "survey.jsonl"
    recorded = dest.read_text().splitlines() if audit else [None] * len(groups)
    results = {}
    lines = []
    for (name, group), line in zip(groups.items(), recorded, strict=True):
        old = json.loads(line)[name] if audit else None
        check(not audit or isinstance(old, dict))
        results[name] = record(group, old)
        output = json.dumps({name: results[name]}, sort_keys=True, separators=(",", ":"))
        check(not audit or line == output)
        lines.append(output)
    summary = summarize(results, groups)
    for p, text in [(dest, "\n".join(lines) + "\n"), (path / "summary.json", lab.encode(summary))]:
        if not audit:
            lab.write_file(p, text)
        check(p.read_text() == text)
    print(
        "AUDITED" if audit else "COMPUTED",
        summary["galaxies"],
        summary["rows"],
        summary["counts"]["free"],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("path", nargs="?", type=Path, default=ROOT / "reports/profile")
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    compute(args.path, args.audit)
