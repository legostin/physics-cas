"""Repeat 076 without network access. Cross-check extrema and the background controls."""

import argparse
import json
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import mpmath as mp

from physics_cas import holdout_lean, lab, workflow
from physics_cas.holdout_rows import Problem
from physics_cas.holdout_wave import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .holdout_inputs import (
    DAILY,
    FLOW,
    FORECAST,
    FROZEN,
    LABELS,
    PROTOCOL,
    ROOT,
    archived,
)
from .holdout_source import sha, sources

PROOFS = ("frozen", "drift", "fault", "ptb", "means", "network", "daily")


def value(x):
    v = Q(x)
    return mp.mpf(v.numerator) / v.denominator


def model(w, t):
    u = t - value(w.reference)
    x = 2 * mp.pi * u / value(w.period)
    slow = 2 * mp.pi * (u - value(w.center)) / value(w.slow)
    return (
        value(w.offset)
        + value(w.drift) * u
        + (value(w.cosine) * mp.cos(x) + value(w.sine) * mp.sin(x)) * mp.cos(slow)
    )


def sample(r):
    # High-precision spot checks, independent of trig() and the secant rule.
    p = Problem.load(r["input"])
    count = 0
    with mp.workdps(55):
        for k, w in p.models.items():
            for label, rows in p.series.items():
                s = r["models"][k]["series"][label]
                for n, row in rows.items():
                    y = s["full"]["rows"][n]
                    e = y["forward"]
                    a, b = map(value, e["outer"])
                    for i in range(17):
                        t = value(row.l + (row.r - row.l) * i / 16)
                        x = model(w, t)
                        check(a - mp.eps * 10**7 <= x <= b + mp.eps * 10**7)
                        count += 1
                    for field in ("minimum_sample", "maximum_sample"):
                        t, l, h = map(value, e[field])
                        check(l - mp.eps * 10**7 <= model(w, t) <= h + mp.eps * 10**7)
                        count += 1
    return count


def validate(r):
    check(sha(ROOT / "research/075-transfer-plan.md") == PROTOCOL)
    check(sha(ROOT / "reports/anchor/forecast.json") == FORECAST)
    s = json.loads((ROOT / "reports/holdout/source.json").read_text())
    check(s["frozen"] == FROZEN and s["rules"] == PROTOCOL and s["forecast"] == FORECAST)
    check(s["files"] == {k: {"source": url, "sha256": h} for k, (url, h) in sources().items()})
    keys = r["frozen"]["rules_sha256"]
    for key in (*LABELS, *DAILY):
        check(r[key]["rules_sha256"] == keys)
    sample_count = sum(sample(r[key]) for key in (*LABELS, *DAILY))
    z = r["ptb"]
    a, b = Q(0), Q(10**6)
    summary = {}
    observed = z["input"]["series"]["PTB_E3_Sr4"]
    for k, out in z["models"].items():
        entry = out["series"]["PTB_E3_Sr4"]
        check(entry["full"]["status"] == "refuted")
        check(entry["shape"]["levels"]["1"]["status"] == "possible")
        lo, hi = map(Q, entry["shape"]["uniform"]["offsets"]["1"])
        a, b = max(a, lo), min(b, hi)
        levels = entry["full"]["levels"]
        if k in ("long", "decade"):
            check(
                [c["calibration"]["status"] for c in levels.values()]
                == ["refuted", "refuted", "possible"]
            )
            check(Q(entry["full"]["required"][0]) > 32)
        for n, m in entry["full"]["rows"].items():
            y, e, pad = map(Q, observed[n][2:])
            left, right = map(Q, m["native"])
            check(Q(m["levels"]["2"]["gap"]) == max(left - y, y - right, 2 * e + pad) - 2 * e - pad)
            check(Q(m["required"][1]) - Q(m["required"][0]) < Q(1, 10**6))
        summary[k] = {
            "C3": entry["full"]["rows"]["C3"]["native"],
            "required": entry["full"]["required"],
            "shift": levels["2"]["calibration"],
            "flat_offset_all_times": [str(lo), str(hi)],
        }
        for key in DAILY:
            check(
                all(
                    s["shape"]["status"] == "possible"
                    for s in r[key]["models"][k]["series"].values()
                )
            )
    check(a < 586 < b)
    counts = [v for f in s["archives"].values() for v in f.values() if "valid_seconds" in v]
    check(
        sum(v["days"] for v in counts)
        == sum(len(rows) for k in DAILY for rows in r[k]["input"]["series"].values())
    )
    return {
        "shared_offset_all_windows": [str(a), str(b)],
        "models": summary,
        "rules_sha256": keys,
        "samples": sample_count,
        "days": sum(v["days"] for v in counts),
        "valid_seconds": sum(v["valid_seconds"] for v in counts),
    }


def run(folder, lean=False):
    from .holdout_figure import figure

    for key, m in archived().items():
        check(tomllib.loads((ROOT / f"examples/holdout/{key}.toml").read_text()) == m)
    flow = workflow.run(FLOW)
    r = flow["results"]
    checks = validate(r)
    lab.write_file(folder / "holdout.json", lab.encode(flow))
    for name, report in r.items():
        lab.write_file(folder / f"{name}.json", lab.encode(report))
    lab.write_file(folder / "controls.json", lab.encode(checks))
    lab.write_file(folder / "comparison.svg", figure(r["ptb"]))
    for name in PROOFS:
        proof = holdout_lean.certificate(r[name])
        lab.write_file(folder / f"{name}.lean", proof)
        if lean:
            print(name, verify(proof, theorem=THEOREM, also=holdout_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
