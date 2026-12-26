"""Generate reflection-symmetric actions and find an independent test of a clock signal."""

import json
from collections import Counter

from . import lab
from .calibrate import display
from .mirror_bounds import Bounds, witness
from .mirror_models import check, label, parse

FORMAT = "physics-cas/mirror/1"


def study(spec):
    p = parse(spec)
    bounds = Bounds(p)
    ids = []
    silent = []
    degenerate = 0
    nominal = {}
    signs = Counter()
    best = {}
    rejected = Counter()
    remaining = []
    nulls = Counter()
    seen = set()
    for axis in p.axes:
        name = label(axis)
        bounds.load(axis)
        c = p.signals(axis, p.nominal)
        e = c[-1]
        seen.add(c)
        if not any(bounds.e):
            silent.append(name)
            continue
        ids.append(name)
        if min(bounds.e) <= 0 <= max(bounds.e):
            degenerate += 1
        accepted = True
        for key, (i, j) in p.pairs.items():
            if e:
                r = 2 * c[p.source] * (c[i] - c[j]) / e
                signs[key] += r < 0
                if key not in nominal or abs(r) < nominal[key][0]:
                    nominal[key] = (abs(r), axis)
            value, where = bounds.bound(key)
            if not value and where is not None:
                nulls[key] += 1
            if key in p.opened and value > p.opened[key]:
                accepted = False
                rejected[key] += 1
            old = best.get(key)
            if old is None or (value, where is None) < (old[0], old[2] is None):
                best[key] = (value, axis, where)
        if accepted:
            remaining.append(name)
    table = {}
    for key, (floor, axis, where) in best.items():
        row = {
            "lower": str(floor),
            "attained": where is not None,
            "cancellations_found": nulls[key],
            "negative_nominal": signs[key],
        }
        if key in nominal:
            r, model = nominal[key]
            row["nominal"] = {"lower": str(r), "model": label(model)}
        if where is not None:
            row["witness"] = witness(p, key, axis, where, floor)
        table[key] = row
    ranks = sorted(best, key=lambda key: -best[key][0])
    result = {
        "format": FORMAT,
        "input": spec,
        "profiles": len(p.catalogue),
        "configurations": sum(p.catalogue.values()),
        "selected": len(p.axes),
        "multiplicity": sum(p.catalogue[x] for x in p.axes),
        "distinct_nominal": len(seen),
        "clock_possible": len(ids),
        "silent": silent,
        "clock_zero_somewhere": degenerate,
        "pairs": table,
        "order": ranks,
        "best": ranks[0] if ranks else None,
        "status": "forecast" if ids else "no_clock",
    }
    if p.opened:
        result["after"] = {
            "rejections": {k: rejected[k] for k in p.opened},
            "unresolved": len(remaining),
            "first": remaining[:16],
        }
        result["status"] = "unresolved" if remaining else "refuted"
    return result


def observe(parent, data):
    check(isinstance(data, dict) and data.keys() == {"opened"} and "opened" not in parent["input"])
    return study(parent["input"] | data)


def audit(report):
    actual = study(report["input"])
    check(lab.encode(actual) == lab.encode(report), "Отчёт mirror не воспроизводится")
    return actual


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Число профилей", report["profiles"], "выбрано", report["selected"])
    print("Возможен отклик часов", report["clock_possible"])
    for k in report["order"][:5]:
        row = report["pairs"][k]
        print(
            k,
            "нижняя граница",
            display(row["lower"]),
            "достигнута" if row["attained"] else "оценка",
        )
    if "after" in report:
        print("Не исключены", report["after"]["unresolved"])
    print("Статус", report["status"])


def main(argv):
    from . import mirror_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "mirror",
        "Проверка симметричных моделей по совместному отклику часов и тел",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=mirror_lean,
    )
