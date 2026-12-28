"""Necessary drift of a common background under bounded nonlinear forcing."""

import json
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q

from . import exposure, lab
from .casimir_shells import check
from .drift_bounds import physical, separate
from .drift_cover import run, sample
from .levels_models import number
from .mixing_cover import Row
from .radiative import interval

FORMAT = "physics-cas/drift/1"


def setup(spec):
    common = {"windows", "baseline", "anchors", "step", "limit", "sampling", "spread"}
    physics = {"source", "picks", "multiplicity", "momentum_ev", "split"}
    check(isinstance(spec, dict) and spec.keys() in (common | {"oscillators"}, common | physics))
    check(spec["sampling"] == "every", "Этот тест требует попадания в каждый момент окна")
    windows = spec["windows"]
    check(isinstance(windows, list) and 2 <= len(windows) <= 64)
    rows = tuple(map(Row.load, windows))
    check({r.side for r in rows} == {-1, 1})
    bounds = interval(spec["baseline"])
    check(bounds.lo < bounds.hi)
    anchors = spec["anchors"]
    check(isinstance(anchors, list) and 1 <= len(anchors) <= 5)
    anchors = tuple(map(number, anchors))
    check(tuple(sorted(set(anchors))) == anchors)
    limit = spec["limit"]
    step = number(spec["step"])
    jump = number(spec["spread"])
    check(jump >= 0 and step > 0 and type(limit) is int and 1 <= limit <= 8192)
    return rows, (bounds.lo, bounds.hi), anchors, step, limit, jump


def parse_band(v):
    check(isinstance(v, dict) and v.keys() == {"amplitude", "period", "residual"})
    p = interval(v["period"])
    A = number(v["amplitude"])
    R = number(v["residual"])
    check(p.lo > 0 and A > 0 and R >= 0)
    return (p.lo, p.hi), A, R


def study(spec):
    rows, slopes, anchors, step, limit, jump = setup(spec)
    # Recenter the free level. For the phase cuts permit the worst possible
    # calibration shift separately on every row, even within one group.
    loose = tuple(replace(r, y=r.y - r.side * jump / 2) for r in rows)
    table = sample(loose, anchors, step)
    out = {"format": FORMAT, "input": deepcopy(spec)}
    if "source" in spec:
        x = interval(spec["split"])
        check(0 < x.lo < x.hi)
        result = physical(spec, rows, loose, slopes, x.lo, x.hi)
        out["reduction"] = result
        if result["status"] == "open":
            return out | {"status": "open", "by": result["by"]}
        bands = result["bands"]
    else:
        bands = spec["oscillators"]
        check(isinstance(bands, list) and 1 <= len(bands) <= 16)
    tests = []
    for v in bands:
        p, A, R = parse_band(v)
        direct = separate(loose, Q(0), A, slopes)
        cuts = []
        for i, (side, b) in enumerate(zip((1, -1), slopes, strict=True)):
            if direct and Q(direct["bounds"][i]["margin"]) > 0:
                cuts.append(
                    {
                        "side": side,
                        "slope": str(b),
                        "status": "excluded",
                        "amplitude_test": direct["bounds"][i],
                        "cells": [],
                    }
                )
            else:
                cuts.append(run(table, p, A, R, b, side, limit))
        tests.append({"band": deepcopy(v), "cuts": cuts})
    out.update(points=[t.record() for t in table], tests=tests)
    ok = all(c["status"] == "excluded" for r in tests for c in r["cuts"])
    return out | (
        {"status": "bounded", "necessary_open_interval": list(map(str, slopes))}
        if ok
        else {"status": "open", "by": "frequency"}
    )


def generate(parent, extra):
    check(
        parent.get("format") == exposure.FORMAT
        and isinstance(extra, dict)
        and "source" not in extra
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
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Не воспроизводятся ограничения на дрейф")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    print("Дрейф", z["status"], z.get("by", ""))
    if "reduction" in z:
        print("Геометрий", len(z["reduction"]["cases"]))
    if "tests" in z:
        print("Частотных интервалов", sum(len(c["cells"]) for t in z["tests"] for c in t["cuts"]))
    if z["status"] == "bounded":
        a, b = z["necessary_open_interval"]
        print("Необходимое условие", a, "< b <", b)


def main(argv):
    from . import drift_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "drift",
        "Проверка необходимого дрейфа для семейства движений",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=drift_lean,
    )
