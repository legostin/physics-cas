"""Discover clock/free-fall tests after eliminating an arbitrary symmetric response."""

import json
from fractions import Fraction as Q

from . import lab
from .calibrate import display
from .reciprocity_design import inspect
from .reciprocity_fit import analyze, nominal
from .reciprocity_predict import predict, validate
from .reciprocity_rows import check, parse

FORMAT = "physics-cas/reciprocity/1"


def study(spec):
    if isinstance(spec, dict) and "later" in spec:
        base = study({k: v for k, v in spec.items() if k != "later"})
        return validate(base, spec["later"])
    p = parse(spec)
    hypotheses = {}
    opened = "opened" in spec
    for k, v in p.targets.items():
        r = analyze(p, v)
        r["signals"] = [list(map(str, x)) for x in v]
        low, high = Q(r["lower"]), Q(r["upper"])
        if opened:
            r["status"] = "refuted" if low > 1 else ("relaxed_fit" if high <= 1 else "unresolved")
        else:
            r["status"] = "separated" if low > 0 else ("blind" if not high else "unresolved")
        hypotheses[k] = r
    least = min(Q(v["lower"]) for v in hypotheses.values())
    best = min(hypotheses, key=lambda k: Q(hypotheses[k]["upper"]))
    upper = Q(hypotheses[best]["upper"])
    status = "forecast"
    if opened:
        status = "refuted" if least > 1 else ("relaxed_fit" if upper <= 1 else "unresolved")
    result = {
        "input": spec,
        "format": FORMAT,
        "fields": list(p.fields),
        "entries": [list(t) for t in p.indices],
        "rows": len(p.probes),
        "nominal": nominal(p),
        "symmetric": p.symmetric,
        "hypotheses": hypotheses,
        "best": best,
        "lower": str(least),
        "upper": str(upper),
        "tight": least == upper,
        "status": status,
        "required": sorted({label for r in hypotheses.values() for label in r["required"]}),
    }
    if p.generator:
        result["generator"] = p.generator
    if result["tight"] and least > 0:
        result["design"] = inspect(p, best, hypotheses[best], result["required"])
    if opened and status != "refuted":
        result["predictions"] = predict(p, spec)
    return result


def observe(parent, data):
    if isinstance(data, dict) and data.keys() == {"later"}:
        return validate(parent, data["later"])
    check(parent["status"] == "forecast" and isinstance(data, dict) and data.keys() == {"opened"})
    return study(parent["input"] | data)


def generate(parent, data):
    from . import mirror

    check(
        parent["format"] == mirror.FORMAT
        and parent["status"] in ("forecast", "no_clock")
        and isinstance(data, dict)
        and data.keys() <= {"depth", "symmetric", "widths"}
    )
    return study({"geometry": parent["input"]} | data)


def audit(report):
    result = study(report["input"])
    check(lab.encode(result) == lab.encode(report), "Отчёт reciprocity не воспроизводится")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    if "generator" in r:
        g = r["generator"]
        print("Назначений", g["total"], "смешанных", g["surviving"], "семейств", len(g["profiles"]))
    print(
        "Каналов",
        r["rows"],
        "независимых проекций сигнала в центральной точке",
        r["nominal"]["visible"],
    )
    for k, h in r["hypotheses"].items():
        print(k, display(h["lower"]), display(h["upper"]), h["status"])
    print("Каналы для нижней оценки", ", ".join(r["required"]) or "нет")
    if r.get("design", {}).get("minimal"):
        print("Минимум каналов для этой границы", r["design"]["minimal"])
    if "predictions" in r:
        print("Прогнозов без подгонки", r["predictions"]["count"])
    if "validation" in r:
        print("Проверено", r["validation"]["tested"], "отклонены", *r["validation"]["failed"])
    print("Статус", r["status"])


def main(argv):
    from . import reciprocity_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "reciprocity",
        "Поиск связей между вариациями констант и свободным падением",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=reciprocity_lean,
    )
