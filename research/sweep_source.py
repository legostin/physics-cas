"""Rebuild 072 from the untouched PTB file. Keep contrasts and fit summaries only."""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import mpmath as mp

from physics_cas import lab, sweep
from physics_cas.dual_scale import check
from physics_cas.sweep_basis import parse, periods
from physics_cas.sweep_solver import fit, forecast, open_forecast
from physics_cas.tone_data import Feasible, trig
from physics_cas.tone_data import test as affine

from .campaign_inputs import write
from .sweep_inputs import BANDS, COMMON, GRID, PROBES, ROOT, SPLITS, archived, local
from .tone_source import HASH, SOURCE, read, real, select


def check_cells(s, cells):
    """At true pi, check the frequency interval and the exposure budget."""
    times = [(real(r.t), real(max(r.left, r.right))) for r in s.rows]
    total = 0
    for l, h, *_ in cells:
        left, right = Q(l), Q(h)
        f, pad = (left + right) / 2, (right - left) / 2
        waves = s.design(f, pad)
        omega, span = 2 * mp.pi * real(f), 2 * mp.pi * real(pad)
        for (t, u), g in zip(times, waves, strict=True):
            dc = abs(mp.cos(t * omega) - real(g.c))
            ds = abs(mp.sin(t * omega) - real(g.s))
            # |nu*(t+dt)-f*t| <= |t|*pad + (f+pad)*|dt|
            check(max(dc, ds) + span * abs(t) + (omega + span) * u <= real(g.error))
            total += 1
    return total


def verify_cost(samples, period, law, expected):
    """Check the actual extremal cosines for the chosen law on every full gate."""
    offset, drift = map(real, law["affine"])
    x, y = map(real, law["wave"])
    amp = mp.sqrt(x * x + y * y)
    phase = mp.atan2(y, x)
    omega = 2 * mp.pi / real(period)
    lower = upper = mp.mpf(0)
    for g in samples.rows:
        t = real(g.t)
        lo = omega * (t - real(g.left)) - phase
        hi = omega * (t + real(g.right)) - phase
        values = [mp.cos(lo), mp.cos(hi)]
        for j in range(int(mp.ceil(lo / mp.pi)), int(mp.floor(hi / mp.pi)) + 1):
            values.append((-1) ** j)
        m = offset + drift * t - real(g.value)
        a, b = [(m + amp * z) / real(g.width) for z in (min(values), max(values))]
        lower = max(lower, a, -b)
        upper = max(upper, abs(a), abs(b))
    check(
        real(expected[0]) <= lower + mp.mpf("1e-50")
        and upper <= real(expected[1]) + mp.mpf("1e-50")
    )
    return [mp.nstr(lower, 11), mp.nstr(upper, 11)]


def split(rows, n):
    x = COMMON | {"grid": GRID, "readings": rows[:n]}
    train = parse(x)
    r = forecast(train, *periods(x))
    key = r["picked"]
    winner = r["probes"][key]
    checks = {"train": verify_cost(train, key, winner["law"], winner["cost"])}
    if n < len(rows):
        # No held value appears in x or in period selection.
        later = parse(x, rows[n:])
        check(max(g.t + g.right for g in train.rows) < min(g.t - g.left for g in later.rows))
        r["test"] = open_forecast(later, r)
        checks["test"] = verify_cost(later, key, winner["law"], r["test"]["cost"])
    return r | {"windows": checks}


def injection(rows):
    """Discard measured frequencies and synthesize a 200 d signal plus bounded noise."""
    out = []
    for i, r in enumerate(rows):
        t, _, w = map(Q, r[:3])
        c = trig(((t - 58400) / 200) % 1)[0]
        value = 525 + (t - 58400) / 10 + 90 * c + w * Q((i * 47 + 43) % 13 - 6, 35)
        out.append([r[0], str(value), *r[2:]])
    return out


def omissions(rows):
    """Remove each measurement once. Check optima against the slope-interval method."""
    counts = Counter()
    passed = {}
    for i, removed in enumerate(rows):
        p = parse(COMMON, rows[:i] + rows[i + 1 :])
        result = fit(p, p.design(0), silent=True)
        k = Q(result["cost"][0])
        for tol, expected in ((k, True), (k - Q(1, 10**12), False)):
            lo = [r.value - tol * r.width for r in p.rows]
            hi = [r.value + tol * r.width for r in p.rows]
            fit_ok = affine([r.t for r in p.rows], lo, hi, True)
            check(isinstance(fit_ok, Feasible) == expected)
        counts[str(k)] += 1
        if k <= 2:
            passed[str(i)] = {"mjd": removed[0], "fit": result}
    return {"histogram": dict(counts), "at_most_two": passed}


def compile_source(path):
    rows = [list(map(str, r)) for r in select(read(path), multiple=1)]
    check(len(rows) == 94)
    inputs = local()
    meta = {
        "sha256": HASH,
        "doi": SOURCE,
        "rows": len(rows),
        "checked": {},
        "splits": {},
        "probes": {},
    }
    for name, (band, target) in BANDS.items():
        x = COMMON | {"readings": rows, "band": band, "target": target, "depth": 13}
        r = sweep.study(x)
        check(r["status"] == "refuted")
        inputs[name] = {"band": band, "target": target, "cells": r["cells"]}
        meta["checked"][name] = check_cells(parse(x), r["cells"])
    for key, extra in (("free", {}), ("centroid", {"centroid": True}), ("flat", {"drift": False})):
        spec = COMMON | {"periods": PROBES, "readings": rows} | extra
        panel = parse(spec)
        meta["probes"][key] = forecast(panel, *periods(spec))
        if key == "free":
            meta["windows"] = {
                p: verify_cost(panel, p, v["law"], v["cost"])
                for p, v in meta["probes"][key]["probes"].items()
            }
    for n in (*SPLITS, len(rows)):
        meta["splits"][str(n)] = split(rows, n)
        print("prefix", n, meta["splits"][str(n)]["picked"], flush=True)
    meta["injected"] = split(injection(rows), 70)
    meta["omissions"] = omissions(rows)
    return inputs, meta


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with mp.workdps(65):
        inputs, meta = compile_source(args.archive)
    output = ROOT / "reports/sweep/source.json"
    if args.write:
        folder = ROOT / "examples/sweep"
        folder.mkdir(parents=True, exist_ok=True)
        write(folder, lambda: inputs)
        lab.write_file(output, lab.encode(meta))
    check(inputs == archived())
    check(meta == json.loads(output.read_text()))
    print("SOURCE_CHECKED", HASH, meta["checked"])


if __name__ == "__main__":
    main()
