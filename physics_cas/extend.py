"""Reconstruct densities on families of backgrounds and test their transverse response."""

import json

from . import lab
from .extend_circle import circle, transfer
from .extend_polynomial import check, describe, fit

FORMAT = "physics-cas/extend/1"


def study(spec):
    check(isinstance(spec, dict))
    report = {"format": FORMAT, "input": spec}
    if "uplift" in spec or "circle" in spec:
        report["circle"] = circle({k: v for k, v in spec.items() if k != "tests"})
        if "tests" in spec:
            report["transfer"] = transfer(report["circle"], spec["tests"])
    else:
        report["extension"] = describe(fit(spec))
    return report


def observe(parent, data):
    if "circle" in parent:
        check(isinstance(data, dict) and set(data) == {"tests"} and "transfer" not in parent)
        return study(parent["input"] | data)
    check(
        "extension" in parent
        and isinstance(data, dict)
        and set(data) == {"paths"}
        and isinstance(data["paths"], list)
        and data["paths"]
    )
    old = parent["input"]
    return study(old | {"paths": old["paths"] + data["paths"]})


def from_uplift(parent, data):
    check("patches" in parent)
    return study({"uplift": parent["input"], "search": data})


def audit(report):
    new = study(report["input"])
    check(lab.encode(new) == lab.encode(report), "Не воспроизводится отчёт extend")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if "extension" in report:
        data = report["extension"]
        print(data["status"], "Ранг", data["rank"], "из", len(data["terms"]))
        if "particular" in data:
            print(data["particular"], "Свободных направлений", len(data["kernel"]))
            for p in data["probes"][:5]:
                print(p)
        else:
            print("Противоречие", data["conflict"])
    else:
        r = report["circle"]
        print(r["status"], r["patch"])
        if "search" in r:
            print("Допущено", r["search"]["magnetic"], "из", r["search"]["trials"])
        if "actions" in r:
            print("Параметры", r["parameters"])
            for law in r["actions"]:
                print(law["density"], "Квадрат скорости", law["fibre_speed_squared"])
            for trial in report.get("transfer", []):
                print("Перенос", trial["point"], trial["status"])
            print("При t > 2 квадрат скорости вдоль окружности больше 8 в единицах c²")


def main(argv):
    from . import extend_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "extend",
        "Восстановление действия и проверка возмущений",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=extend_lean,
    )
