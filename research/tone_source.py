"""Verify an original PTB archive locally and export only computed contrasts and diagnostics."""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
from zipfile import ZipFile

import mpmath as mp

from physics_cas import lab
from physics_cas.tone_circle import check
from physics_cas.tone_data import Feasible, Series, parse_rows, reduce_series

from .campaign_inputs import write
from .coherence_inputs import ROOT
from .tone_inputs import CASES, RESPONSE, SUPPORT, archived, local

HASH = "58cfad17eb015df9a4097b3df33ff9ed3ad1f6d32a839cc80e68710703458a17"
SOURCE = "https://doi.org/10.7795/720.20210126"


def read(path):
    check(
        hashlib.sha256(path.read_bytes()).hexdigest() == HASH,
        "Контрольная сумма архива PTB не совпала",
    )
    lines = ZipFile(path).read("frequency_ratios.csv").decode("utf-8-sig").splitlines()
    check(len(lines) == 108 and "1.4959916185449" in lines[0])
    return [tuple(Q(v) if v else None for v in line.split("\t")) for line in lines[1:]]


def select(data, *, swap=False, short=False, point=False, multiple=3):
    selected = []
    for t, l, u, y, stat, total in data:
        check(0 < stat <= total)
        if l is None or u is None:
            continue
        if swap and u < l:
            l, u = u, l
        if not l <= t <= u or (short and u - l > 1):
            continue
        selected.append([t, y, multiple * total, t if point else l, t if point else u])
    return sorted(selected)


def run(rows, period, drift, jitter):
    samples = parse_rows([list(map(str, r)) for r in rows], Q(period), jitter)
    s = Series(samples, drift)
    contrasts, test, w = reduce_series(s, 14)
    data = {"period": period, "response": str(RESPONSE), "cuts": [r.values() for r in contrasts]}
    return data, test, w, s


def chi(data):
    # Check the interpretation of absolute errors via the published scatter.
    w = [1 / (row[-1] * row[-1]) for row in data]
    m = sum(r[3] * v for r, v in zip(data, w, strict=True)) / sum(w)
    value = sum(v * (r[3] - m) ** 2 for r, v in zip(data, w, strict=True)) / (len(data) - 1)
    check(Q("1.85") < value < Q("1.95"))
    return f"{float(value):.8f}"


def real(v):
    x = Q(v)
    return mp.mpf(x.numerator) / x.denominator


def validate(data, rows, sol, w, s, jitter):
    """Recompute every necessary inequality and a sufficient real witness.
    Use actual trigonometric extrema instead of the Lipschitz enclosure.
    """
    period = data["period"]
    freq = 2 * mp.pi / period
    seen = []
    for t, y, width, start, end in rows:
        at = real(t) * freq
        seen.append(
            (t, y, width, mp.cos(at), mp.sin(at), real(max(t - start, end - t) + jitter) * freq)
        )
    for cut, recipe in s.recipes.items():
        check(all(k > 0 for _, _, k in recipe))
        h = sum(k * (rows[i][1] - rows[j][1] + rows[i][2] + rows[j][2]) for i, j, k in recipe)
        scale = real(cut.h / h)
        check(
            h > 0 and (not s.drift or sum(k * (rows[i][0] - rows[j][0]) for i, j, k in recipe) == 0)
        )
        dc, ds = [scale * sum(k * (seen[i][l] - seen[j][l]) for i, j, k in recipe) for l in (3, 4)]
        err = scale * sum(k * (seen[i][5] + seen[j][5]) for i, j, k in recipe)
        check(abs(dc - cut.c) + abs(ds - cut.s) + err < cut.delta)

    witness = sol["inner"]["witness"]
    phase = mp.atan2(real(witness["sin"]), real(witness["cos"]))
    offset, slope = (real(w["inner"][k]) for k in ("offset", "drift"))
    a = real(witness["amplitude"])
    margins = []
    for t, y, width, start, end in rows:
        lo = real(start - jitter) * freq - phase
        hi = real(end + jitter) * freq - phase
        extrema = [mp.cos(lo), mp.cos(hi)]
        for j in range(int(mp.ceil(lo / mp.pi)), int(mp.floor(hi / mp.pi)) + 1):
            extrema.append((-1) ** j)
        bias = offset + slope * real(t) - real(y)
        gap = real(width) - max(abs(bias + a * x) for x in extrema)
        check(gap >= -mp.mpf("1e-46"))
        margins.append(gap)
    check([c.values() for c in sorted(s.recipes)] == data["cuts"])
    return {
        "contrasts": len(data["cuts"]),
        "samples": len(rows),
        "valid_inner": len(margins),
        "smallest_margin": mp.nstr(min(margins), 8),
        "bias": w["inner"],
    }


def omission(rows, inputs, meta):
    """Cross-check exhaustive deletion with a small family of proofs.

    One failed row can invalidate only covers that depend on this row.
    After the two largest single losses, omit the remaining intersection
    in a single batch. Check the resulting cover and its bound explicitly.
    """
    jitter = Q("0.05")
    index = list(range(len(rows)))
    bounds = []
    for i in index:
        _, sol, _, _ = run(rows[:i] + rows[i + 1 :], 400, True, jitter)
        bounds.append(Q(sol["outer"]["upper"]) / RESPONSE)
    ranked = sorted(index, key=bounds.__getitem__, reverse=True)
    registry = {}
    common = set(index)
    for j, name in enumerate(("line400", *SUPPORT)):
        omit = set() if not j else {ranked[j - 1]} if j <= 2 else common.copy()
        kept = [i for i in index if i not in omit]
        subset = [rows[i] for i in kept]
        data, sol, w, s = run(subset, 400, True, jitter)
        cap = Q(sol["outer"]["upper"]) / RESPONSE
        check(cap <= max(bounds))
        if not j:
            check(data == inputs[name])
        else:
            inputs[name] = data
            with mp.workdps(65):
                meta["checks"][name] = validate(data, subset, sol, w, s, jitter)
        # Use *only* the constraints used to prove this upper cap.
        ids = sorted(s.recipes)
        used = {k for *_, k in sol["outer"]["cover"]}
        dependencies = {
            str(k): sorted({kept[r] for a, b, m in s.recipes[ids[k]] for r in (a, b) if m})
            for k in sorted(used)
        }
        common.intersection_update(set().union(*dependencies.values()))
        registry[name] = {"omitted": sorted(omit), "dependencies": dependencies, "upper": str(cap)}
    check(not common)
    return {
        "experiments": len(rows),
        "minimum": str(min(bounds)),
        "maximum": str(max(bounds)),
        "most_influential_mjd": str(rows[ranked[0]][0]),
        "cover": registry,
    }


def compile_source(path):
    data = read(path)
    rows = select(data)
    check(len(rows) == 94)
    meta = {
        "doi": SOURCE,
        "sha256": HASH,
        "rows": len(data),
        "reduced_chi_squared": chi(data),
        "without_window": sum(l is None or u is None for _, l, u, *_ in data),
        "reversed": [str(t) for t, l, u, *_ in data if l is not None and u is not None and u < l],
        "range": list(map(str, [rows[0][0], rows[-1][0]])),
        "checks": {},
    }
    # Constant bias only. The smallest common factor gives an exact
    # independent diagnostic of the scatter for the actual subset.
    meta["constant_factor"] = str(
        max(3 * (a[1] - b[1]) / (a[2] + b[2]) for a in rows for b in rows)
    )
    meta["null"] = {}
    for k in [2, 3, 5]:
        sample = parse_rows(
            [list(map(str, r)) for r in select(data, multiple=k)], Q(400), Q("0.05")
        )
        meta["null"][str(k)] = [isinstance(Series(sample, d).null, Feasible) for d in (False, True)]
    inputs = local()
    for name, config in CASES.items():
        point = config.get("point", False)
        subset = select(data, **{k: v for k, v in config.items() if k not in ("drift", "period")})
        jitter = Q(0) if point else Q("0.05")
        item, sol, w, s = run(subset, config["period"], config["drift"], jitter)
        with mp.workdps(65):
            meta["checks"][name] = validate(item, subset, sol, w, s, jitter)
        inputs[name] = item
    meta["leave_one_out"] = omission(rows, inputs, meta)
    return inputs, meta


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    inputs, metadata = compile_source(args.archive)
    record = ROOT / "reports/tone/source.json"
    if args.write:
        folder = ROOT / "examples/tone"
        folder.mkdir(parents=True, exist_ok=True)
        write(folder, lambda: inputs)
        lab.write_file(record, lab.encode(metadata))
    check(inputs == archived())
    check(metadata == json.loads(record.read_text()))
    print("SOURCE_CHECKED", metadata["sha256"], metadata["rows"], len(metadata["checks"]))


if __name__ == "__main__":
    main()
