"""Bound an affine slope for arbitrary positive exposures and uncertain phase."""

import json
from copy import deepcopy
from dataclasses import replace

from . import drift, lab
from .casimir_shells import check
from .levels_models import number
from .mixing_cover import Row
from .phase_bounds import pair, physical
from .phase_cover import Band, run
from .radiative import interval

FORMAT = "physics-cas/phase/1"


def setup(spec):
    common = {"windows", "sampling", "spread", "baseline", "direction", "pivot", "limit"}
    check(
        isinstance(spec, dict)
        and spec.keys() in (common | {"bands"}, common | {"source", "segments"})
    )
    check(spec["sampling"] == "free")
    data = spec["windows"]
    check(isinstance(data, list) and 2 <= len(data) <= 256)
    rows = tuple(map(Row.load, data))
    check({v.side for v in rows} == {-1, 1})
    base = interval(spec["baseline"])
    side = spec["direction"]
    check(side in ("lower", "upper") and base.lo < base.hi)
    slopes = (base.lo, base.hi)
    if side == "upper":
        slopes = -base.hi, -base.lo
        rows = tuple(replace(r, y=-r.y, side=-r.side) for r in rows)
    spread = number(spec["spread"])
    pivot = number(spec["pivot"])
    limit = spec["limit"]
    check(spread >= 0 and pivot > 0 and type(limit) is int and 1 <= limit <= 32768)
    return rows, slopes, spread, pivot, limit


def parse_band(v):
    check(isinstance(v, dict) and v.keys() == {"period", "amplitude", "drive", "error", "origin"})
    p = interval(v["period"])
    A, R, d, o = (number(v[k]) for k in ("amplitude", "drive", "error", "origin"))
    check(p.lo > 0 and A > 0 and min(R, d) >= 0)
    return Band((p.lo, p.hi), A, R, d, o)


def segments(v):
    check(isinstance(v, list) and 1 <= len(v) <= 24)
    out = []
    for row in v:
        check(isinstance(row, list) and len(row) == 3)
        l, h, p = map(number, row)
        check(0 < l < h and (not out or out[-1][1] == l))
        out.append((l, h, p))
    return out


def study(spec):
    rows, slopes, spread, pivot, limit = setup(spec)
    v = {"format": FORMAT, "input": deepcopy(spec)}
    if "source" in spec:
        r = physical(spec["source"], rows, slopes, spread, segments(spec["segments"]))
        v["reduction"] = r
        if r["status"] == "open":
            return v | {"status": "open", "by": r["by"]}
        bands = [parse_band(a["band"]) for a in r["envelopes"]]
    else:
        z = spec["bands"]
        check(isinstance(z, list) and 1 <= len(z) <= 24)
        bands = list(map(parse_band, z))
        amp = max(t.limit for t in bands)
        proof = pair(rows, amp, spread, slopes[0])
        if proof is None:
            return v | {"status": "open", "by": "baseline"}
        v["far"] = proof
    v["tests"] = [run(rows, b, slopes, spread, pivot, limit) for b in bands]
    if any(t["status"] == "open" for t in v["tests"]):
        return v | {"status": "open", "by": "phase"}
    slope = slopes[1]
    if spec["direction"] == "upper":
        slope = -slope
    return v | {"status": "bounded", "strict": {spec["direction"]: str(slope)}}


def generate(parent, extra):
    check(
        parent.get("format") == drift.FORMAT and isinstance(extra, dict) and "source" not in extra
    )
    return study(extra | {"source": parent["input"]})


def observe(parent, extra):
    check(
        parent.get("format") == FORMAT
        and isinstance(extra, dict)
        and extra
        and "source" not in extra
    )
    return study(parent["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не воспроизводятся ограничения по фазе")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    print("Проверка по фазе", z["status"], z.get("by", ""))
    if "tests" in z:
        print("Прямоугольников", sum(len(v["cells"]) for v in z["tests"]))
    if "strict" in z:
        op = ">" if "lower" in z["strict"] else "<"
        print("Необходимое условие", "b", op, next(iter(z["strict"].values())))


def main(argv):
    from . import phase_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "phase",
        "Проверка произвольных положительных средних по частоте и фазе",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=phase_lean,
    )
