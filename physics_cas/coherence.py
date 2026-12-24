"""Discover cross-source identities, forecast withheld observations, and design completions."""

import json

from . import lab
from .bands import Band
from .coherence_fit import feasible, group, predict
from .coherence_models import bounds, check, parse
from .coherence_rank import Design
from .responses import Reading

FORMAT = "physics-cas/coherence/1"


def study(spec, *, proof=None):
    p = parse(spec)
    groups = group(p.observations)
    design = Design(p).study(proof)
    n = len(p.channels)
    fit = feasible(n, groups, proof)
    out = {
        "format": FORMAT,
        "input": spec,
        "structure": design,
        "fit": fit,
        "rows": {
            k: list(map(str, r.band.row))
            for k, r in (p.observations | p.probes | p.targets).items()
        },
    }
    if "direction" not in fit:
        return out | {"status": "incompatible"}
    out["forecasts"] = {k: predict(n, groups, t, proof) for k, t in p.targets.items()}
    if spec.get("tested"):
        opened = dict(p.observations)
        for k, band in spec["tested"].items():
            t = p.targets[k]
            opened[k] = Reading(k, t.source, Band(t.band.row, *bounds(band)))
        out["joint"] = feasible(n, group(opened), proof)
        return out | {"status": "retained" if "direction" in out["joint"] else "refuted"}
    return out | {"status": "forecast"}


def observe(parent, data):
    check(parent["status"] == "forecast" and isinstance(data, dict) and len(data) == 1)
    return study(updated(parent["input"], data))


def updated(spec, data):
    if "tested" in data:
        check(data["tested"])
        return spec | data
    p = parse(spec)
    readings = data.get("readings")
    check(isinstance(readings, dict) and readings and readings.keys() <= p.probes.keys())
    cost = sum(p.costs[k] for k in readings)
    check(cost <= p.budget, "Превышен бюджет")
    probes = spec["probes"].copy()
    obs = spec["observations"].copy()
    for k, band in readings.items():
        raw = probes.pop(k).copy()
        raw.pop("cost", None)
        raw.pop("error")
        lo, hi = bounds(band)
        check(hi - lo <= 2 * p.probes[k].band.hi, "Интервал показания шире заявленной погрешности")
        obs[k] = raw | {"band": band}
    return spec | {"observations": obs, "probes": probes, "budget": p.budget - cost}


def audit(report, *, proof=None):
    r = study(report["input"], proof=proof)
    check(lab.encode(report) == lab.encode(r), "Отчёт coherence не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def equation(item):
    return (
        " + ".join(w + "*" + "*".join(labels) for w, labels in item["terms"]).replace("+ -", "- ")
        + " = 0"
    )


def summary(report):
    print("Статус", report["status"])
    structure = report["structure"]
    for r in structure["current"]["relations"]:
        print("Связь", equation(r))
    for k, t in structure["current"]["targets"].items():
        print(k, equation(t["relation"]) if "relation" in t else "однозначной формулы нет")
        if k in report.get("forecasts", {}):

            def interval(v):
                a, b = v["ends"]
                l, r = v["closed"]
                return ("[" if l else "(") + (a or "-∞") + ", " + (b or "+∞") + ("]" if r else ")")

            print("Прогноз", " ∪ ".join(map(interval, report["forecasts"][k]["ranges"])))
    if report["status"] == "forecast" and (add := structure["selected"]["add"]):
        print("Для общего положения", ", ".join(add))

    if report["status"] == "forecast":
        best = structure["minimax"]["selected"]
        print("Гарантированно ограничено", best["finite"], "из", len(report["forecasts"]))
        if best["add"]:
            print("Для гарантии", ", ".join(best["add"]), "радиус", best["worst"])


def main(argv):
    from . import coherence_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "coherence",
        "Общий отклик при неизвестных амплитудах источников",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=coherence_lean,
    )
