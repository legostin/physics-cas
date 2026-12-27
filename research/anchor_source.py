"""Rebuild derived contrasts without distributing the PTB archive or the paper."""

import argparse
import json
import re
import subprocess
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import ceil, comb, floor
from pathlib import Path

from physics_cas import anchor_speed, lab
from physics_cas.anchor_geometry import check
from physics_cas.budget_fit import observations
from physics_cas.tone_data import trig

from .anchor_inputs import (
    ARTICLE,
    CASES,
    DECADE,
    DIGEST,
    PDF,
    PI_UP,
    PROVIDERS,
    ROOT,
    TRIAL,
    contrasts,
    day,
    setup,
)
from .inputs_toml import write
from .tone_source import HASH, SOURCE, read, select


def parse_paper(text):
    def block(k, n=19):
        section = text.split(f"Table {k}. Same as ")
        check(len(section) == 2)
        data = [
            line.strip().replace("∗", "").replace("−", "-").split()
            for line in section[1].splitlines()
            if re.match(r"\s*\d{3}(?:-\d)?∗?\s+", line)
        ][:n]
        check(len(data) == n and len({c[0] for c in data}) == n)
        return data

    dates = {c[0]: c for c in block(3, 18)}
    # Gain is at least 0.98, Eq. (6). The extra 0.25 allows rounding to
    # the nearest 0.1, independently on y, three sigma terms and S.
    data = {k: {} for k in PROVIDERS}
    intervals = {}
    width = Q(5946, 86400)
    start = day("2016-04-26") + Q(3785, 86400)
    lengths = 0
    for v, s, r in zip(block(5), block(7), block(11), strict=True):
        check(len(v) == 6 and len(s) == 15 and len(r) == 5)
        check(v[0] == s[0] == r[0] and s[6] == r[4] and s[2] == s[5] == "±")
        d = dates[v[0].split("-")[0]]
        label = "s" + v[0].replace("-", "_")
        t = day(d[2])
        u = start + (Q(d[3]) - 1) * width
        end = u + Q(d[5]) * width
        check(int(v[1]) == int(v[4]) - int(v[2]) + 1 and 1 <= int(v[2]) <= int(v[4]) <= Q(d[5]))
        lengths += int(v[1])
        # Enclose both conventions plus a one-day margin.
        l, h = t - 1, t + 16
        check(l <= u <= end <= h and t + 1 + Q(d[5]) * width <= h)
        intervals[label] = floor(u) - t
        bands = {
            k: [Q(s[i]) + sign * (3 * Q(s[i + 2]) + Q(r[3]) + Q(1, 4)) for sign in (-1, 1)]
            for k, i in (("mecm", 1), ("adam", 4))
        }
        check(all(a <= -14 and b >= 0 for a, b in bands.values()))
        bands["combined"] = [min(x for x, _ in bands.values()), max(x for _, x in bands.values())]
        for k, (_, upper) in bands.items():
            data[k][label] = [l, h, str(1000 * upper / Q("0.98"))]
    check(lengths == 1362 and set(intervals.values()) == {3, 4})
    return data, {
        "doi": ARTICLE,
        "source": PDF,
        "sha256": DIGEST,
        "segments": 19,
        "sessions": 18,
        "tables": [3, 5, 7, 11],
        "orbits": lengths,
        "date_offset_days": intervals,
        "pad": "1/4",
        "gain_min": "49/50",
        "lower_at_most": -14000,
    }


def paper(path):
    check(sha256(path.read_bytes()).hexdigest() == DIGEST, "Контрольная сумма статьи не совпала")
    text = subprocess.check_output(
        ["pdftotext", "-layout", "-enc", "UTF-8", str(path.resolve()), "-"], encoding="utf-8"
    )
    return parse_paper(text)


def direct(raw, k, jitter, summaries):
    """Independent interval division, exhaustive losses. No solver calls."""
    sides = [[], []]
    for i, j in combinations(range(len(raw)), 2):
        _, y, w, l, r = raw[i]
        _, z, e, u, v = raw[j]
        short, long = u - r - 2 * jitter, v - l + 2 * jitter
        if short <= 0:
            continue
        for a, sign in enumerate((1, -1)):
            delta = sign * (z - y) - k * (w + e)
            sides[a].append((min(delta / short, delta / long), i, j))
    for seq in sides:
        seq.sort(reverse=True)
    for q in range(3):
        results = []
        for removed in combinations(range(len(raw)), q):
            bounds = [
                next(s for s, i, j in seq if i not in removed and j not in removed) for seq in sides
            ]
            for key, expected in zip(("plus", "minus"), bounds, strict=True):
                gap, lo, hi = next(
                    (g, l, h)
                    for i, j, g, l, h in summaries[key]
                    if i not in removed and j not in removed
                )
                check(min(Q(gap) / Q(lo), Q(gap) / Q(hi)) == expected)
            results.append(max(Q(0), sum(bounds) / 2))
        check(len(results) == comb(len(raw), q))
        yield {"tested": len(results), "zero": results.count(0), "lower": str(min(results))}


def extract(raw, k, jitter=Q(1, 20)):
    rows = observations([list(map(str, r)) for r in raw], Q(k), jitter)
    tables = anchor_speed.rates(rows)
    levels = [anchor_speed.tolerate(tables, i) for i in range(3)]
    rates = {
        k: [c.record() for c in anchor_speed.retain(table, 2)]
        for k, table in zip(("plus", "minus"), tables, strict=True)
    }
    exhaustive = list(direct(raw, Q(k), jitter, rates))
    for level, other in zip(levels, exhaustive, strict=True):
        check(level["lower"] == other["lower"])
    span = [str(min(r[1] for r in rows)), str(max(r[2] for r in rows))]
    reduced = contrasts({"span": span, "rates": rates})
    check(
        [
            (x["lower"], x["removed"])
            for x in anchor_speed.analyze(reduced | {"losses": 2})["levels"]
        ]
        == [(s["lower"], s["removed"]) for s in levels]
    )
    return reduced, {"rows": len(raw), "multiplier": k, "checks": exhaustive}


def verify_clock(raw, spec=TRIAL):
    """Upper witness on every instant of every gate, including the drifting part."""
    period, slow, a, b, u, v = (
        Q(spec[k]) for k in ("period", "slow", "offset", "drift", "cos", "sin")
    )
    # Use a rational upper bound for the sinusoidal amplitude.
    from math import isqrt

    amp2 = u * u + v * v
    amp = Q(isqrt(amp2.numerator * 10**24 // amp2.denominator) + 1, 10**12)
    bound = abs(b) + amp * 2 * PI_UP * (1 / period + 1 / slow)
    costs = []
    for t, value, w, l, h in raw:
        z = t - spec["reference"]
        c, s, e = trig(z / period)
        d, _, err = trig((z - spec["slow_center"]) / slow)
        est = a + b * z + (u * c + v * s) * d
        pad = amp * (e + err + e * err) + bound * (max(t - l, h - t) + Q(1, 20))
        costs.append((abs(est - value) + pad) / w)
    return {
        "model": spec,
        "maximum": str(max(costs)),
        "tightest": costs.index(max(costs)),
        "passed": sum(z <= 2 for z in costs),
        "rounded_up": str(Q(ceil(max(costs) * 10**9), 10**9)),
    }


def compile_source(path, pdf):
    data = read(path)
    raw = select(data, multiple=1)
    signals, meta = paper(pdf)
    result = {
        "mission": meta,
        "ptb": {"sha256": HASH, "doi": SOURCE},
        "cases": {},
        "trial": verify_clock(raw),
        "decade": verify_clock(raw, DECADE),
    }
    tables = {}
    for name, k in CASES.items():
        tables[name], result["cases"][name] = extract(raw, k)
    return setup(tables, signals), result


def main():
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("pdf", type=Path)
    p.add_argument("--build", type=Path)
    a = p.parse_args()
    inputs, result = compile_source(a.archive, a.pdf)
    if a.build:
        check(a.build.resolve().is_relative_to((ROOT / "build").resolve()))
        write(a.build, inputs)
        lab.write_file(a.build / "source.json", lab.encode(result))
    else:
        import tomllib

        for name, row in inputs.items():
            check(tomllib.loads((ROOT / f"examples/anchor/{name}.toml").read_text()) == row)
        check(result == json.loads((ROOT / "reports/anchor/source.json").read_text()))
        print("SOURCE_VERIFIED")


if __name__ == "__main__":
    main()
