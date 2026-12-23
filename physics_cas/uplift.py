"""Inverse circle reduction, test design and geometry-only torus obstructions."""

import json

from . import lab
from .uplift_cone import cone
from .uplift_geometry import verify_chart
from .uplift_search import analyze
from .uplift_system import check, vector

FORMAT = "physics-cas/uplift/1"


def study(spec):
    check(isinstance(spec, dict))
    report = {"format": FORMAT, "input": spec}
    if "channels" in spec or "exterior" in spec:
        report.update(cone(spec))
        return report
    data, r, answer, rival = analyze(spec)
    report["reduction"] = data
    if "test" in spec:
        test = spec["test"]
        check(answer is not None and isinstance(test, dict))
        if set(test) == {"point"}:
            point = vector(test["point"], 2 * r.n)
        else:
            check(set(test) == {"symbolic"} and test["symbolic"] is True)
            point = None
        report["chart"] = verify_chart(r, answer, rival, point)
    return report


def from_channels(parent):
    check("parent" in parent["input"] and "probe" not in parent["input"])
    return study({"channels": parent["input"]})


def observe(parent, data):
    spec = parent["input"]
    check(
        isinstance(data, dict) and set(data) == {"test"} and "fields" in spec and "test" not in spec
    )
    return study(spec | data)


def audit(report):
    new = study(report["input"])
    check(lab.encode(new) == lab.encode(report), "Не воспроизводится отчёт uplift")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if "patches" in report:
        for key, row in report["patches"].items():
            print(key, row)
        return
    r = report["reduction"]
    print(r["status"], "Ранг", r["required_rank"], "Формы", r["forms"])
    if "action" in r:
        print(r["action"])
        plan = r["design"]
        print("Ранг системы", plan["rank"], "из", len(r["unknowns"]), "Добавить", plan["added"])
        if "competitor" in r:
            print("Конкурент", r["competitor"])
        if "chart" in report:
            print("Прямая проверка", report["chart"])
    else:
        print(r["reason"], r.get("contradiction", r.get("formal")))


def main(argv):
    from . import spectral_cli, uplift_lean

    return spectral_cli.main(
        argv,
        "uplift",
        "Восстановление пятимерной теории и проверка геометрии",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=uplift_lean,
    )
