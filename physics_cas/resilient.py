"""Sparse model discovery and minimum-cost measurements under arbitrary group faults."""

import json
from fractions import Fraction as Q

from . import lab
from .resilient_fit import models, survey
from .resilient_models import check, read
from .resilient_plan import design

FORMAT = "physics-cas/resilient/1"


def study(spec, saved=None):
    if isinstance(spec, dict) and "curve" in spec:
        from . import resilient_curve

        return {
            "format": FORMAT,
            "input": spec,
            "objective": "slope",
            **resilient_curve.study(spec),
        }
    p = read(spec)
    report = {
        "format": FORMAT,
        "input": spec,
        "basis": dict(zip(p.names, p.basis, strict=True)),
        "objective": "structure" if p.tolerance is None else "diameter",
        "pulses": p.pulses,
        "menu": [item.band.name for item in p.menu],
    }
    report.update(survey(p, None if saved is None else saved["trials"]))
    candidates = models(p, report)
    report["supports"] = [[p.names[j] for j in ids] for ids in candidates]
    report["all_active"] = bool(candidates) and all(
        len(report["trials"][i]["ids"]) == p.terms + len(p.always) for i in report["minimal"]
    )
    if not candidates:
        report["status"] = "conflict"
        return report
    plan = design(p, candidates, None if saved is None else saved["plan"])
    report["plan"] = plan
    if spec.get("precision"):
        from .resilient_precision import margin

        report["precision"] = margin(p, candidates, None if saved is None else saved["precision"])
        t = report["precision"].get("scale")
        check((t is None or Q(t) > 1) == (plan["status"] == "guaranteed"))
    if p.tolerance is not None and plan["status"] == "guaranteed":
        plan["diameter"] = str(
            max(
                abs(Q(v))
                for pair in plan["proof"]
                for node in pair["nodes"]
                for v in node.get("range", [])
            )
        )
    report["status"] = (
        "ambiguous"
        if plan["status"] == "impossible"
        else ("open" if plan["selected"] else "resolved")
    )
    return report


def observe(parent, data):
    if parent["objective"] == "slope":
        check(
            isinstance(data, dict)
            and set(data) == {"curve"}
            and isinstance(data["curve"], list)
            and data["curve"]
        )
        spec = parent["input"]
        return study(spec | {"curve": spec["curve"] + data["curve"]})
    check(isinstance(data, dict) and set(data) == {"opened"})
    spec = parent["input"]
    new = data["opened"]
    check(isinstance(new, dict) and new and new.keys() <= set(parent["menu"]))
    return study(spec | {"opened": spec.get("opened", {}) | new})


def simulate(parent, model, overrides=None):
    from . import hidden
    from .collision_series import propagate

    check("collision" in parent["input"] and parent["status"] == "open")
    _, space, _, weights = hidden.run(model["input"])
    check(weights is not None)
    selected = parent["plan"]["selected"]
    if overrides is None:
        overrides = {}
    check(isinstance(overrides, dict) and overrides.keys() <= set(selected))
    opened = {}
    for key in selected:
        pulse = parent["pulses"][key]
        value = propagate(space, weights, pulse)["right"]["delay"][str(pulse["power"])]
        opened[key] = overrides.get(key, value)
    return observe(parent, {"opened": opened})


def audit(report):
    fresh = study(report["input"], report)
    check(lab.encode(report) == lab.encode(fresh), "Сертификаты resilient не подтверждают отчёт")
    return fresh


def replay(path):
    saved = json.loads(path.read_text())
    new = study(saved["input"])
    check(lab.encode(saved) == lab.encode(new), "Не воспроизводится расчёт resilient")
    return new


def summary(report):
    print("Результат", report["status"])
    if report["objective"] == "slope":
        if "relative" in report:
            print("Верхняя граница относительного наклона", report["relative"])
        if "lower" in report.get("boundary", {}):
            print("Граница роста", *[report["boundary"][k]["growth"] for k in ("lower", "upper")])
        return
    print("Допустимых наборов членов предельного размера", len(report["supports"]))
    print("Диапазоны прогноза", report["ranges"] if report["ranges"] is not None else "вся прямая")
    plan = report.get("plan", {})
    if "precision" in report:
        print("Порог общего множителя ошибок", report["precision"].get("scale", "∞"))
    if plan.get("selected"):
        print("Измерения", *plan["selected"], "стоимость", plan["cost"])


def main(argv):
    from . import resilient_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "resilient",
        "Выбор опытов при возможных отказах целых серий",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=resilient_lean,
    )
