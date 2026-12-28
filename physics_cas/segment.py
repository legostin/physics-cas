"""Certify lines of initial states and design a robust two-hypothesis test."""

import json

from . import evolve, lab, relay
from .mixing_cover import check
from .segment_design import opening, optimum, slots, summarize
from .segment_family import prepare

FORMAT = "physics-cas/segment/1"


def study(spec, *, saved=None):
    check(isinstance(spec, dict))
    out = {"format": FORMAT, "input": spec}
    if "models" not in spec:
        return out | prepare(spec)
    check({"models", "calendar"} <= spec.keys() <= {"models", "calendar", "measurements"})
    models = spec["models"]
    keys = relay.named(models, 2)
    check(len(keys) == 2)
    A, B = [prepare(models[k]) for k in keys]
    check(A["status"] == B["status"] == "covered", "Не проверено всё семейство")
    req = spec["calendar"]
    rows = slots(A, B, req)
    fit = optimum(rows, req["resolution"], saved["plan"] if saved is not None else None)
    plan = summarize(rows, keys, fit)
    status = "separated" if plan["gap"] != "0" else "unresolved"
    # On a single three-date series with an independent affine background,
    # equality of the contrast is sufficient to match all three readings.
    if len(req["instruments"]) == 1 and plan.get("triple"):
        key = next(iter(req["instruments"]))
        if req["instruments"][key]["background"] == "line" and plan["triple"][key]["common"]:
            check(status != "separated")
            status = "alias"
            plan["halfwidth"] = ["0", "0"]
    if "measurements" in spec:
        check(status == "separated", "Нет гарантированного разделения")
        out["opening"] = opening(plan, spec["measurements"])
        status = "compatible" if out["opening"]["consistent"] else "refuted"
    return out | {"plan": plan, "status": status}


def generate(parent, request):
    check(
        parent.get("format") == evolve.FORMAT
        and "orbit" in parent
        and isinstance(request, dict)
        and not {"source", "models"} & request.keys()
    )
    return study(request | {"source": parent["input"]})


def join(parents, calendar):
    check(all(r.get("format") == FORMAT and r["status"] == "covered" for r in parents.values()))
    return study({"models": {k: r["input"] for k, r in parents.items()}, "calendar": calendar})


def observe(parent, extra):
    check(
        "plan" in parent
        and parent["status"] == "separated"
        and "measurements" not in parent["input"]
        and isinstance(extra, dict)
        and extra.keys() == {"measurements"}
    )
    return study(parent["input"] | extra, saved=parent)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"], saved=report)
    check(lab.encode(z) == lab.encode(report), "Не подтверждается сертификат семейства")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Итог", report["status"])
    if "plan" not in report:
        print("Диапазон параметра", *report["input"]["range"])
        print("Оценка энергии", report["guard"]["energy"]["status"])
        return
    plan = report["plan"]
    print("Гипотезы", *plan["labels"])
    print("Строк календаря", plan["count"], "выбрано", len(plan["observations"]))
    if report["status"] == "alias":
        print("Общий диапазон", *next(iter(plan["triple"].values()))["common"])
    else:
        print("Границы порога различимости", *plan["halfwidth"])
    for line in plan["observations"]:
        print(line["instrument"], line["time"], line["weight"])
    if "opening" in report:
        print("Совместимы", *report["opening"]["consistent"])


def main(argv):
    from . import segment_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "segment",
        "Сравнение непрерывных семейств траекторий",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=segment_lean,
    )
