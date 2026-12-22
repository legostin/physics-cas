"""Match theories after specifying physical sources and observables."""

import json

from . import lab
from .drive_models import check
from .response_search import audit, observe, study


def replay(path):
    saved = json.loads(path.read_text())
    r = study(saved["input"])
    check(lab.encode(r) == lab.encode(saved), "Повторный расчёт отличается от отчёта")
    return r


def summary(r):
    for key, m in r["models"].items():
        if m["squared"]:
            print(key, "• параметры в квадрате", *m["squared"])
        print(key, "•", m["scope"], "•", m["response"], "•", r["training"][key]["status"])
    for name, item in r["structure"].items():
        print(name, "• символическое совпадение •", item["global"]["status"])
        for locus in item["discovered"]:
            print("  совпадение при z =", locus["z"])
        for line, records in item["lines"].items():
            print(" ", line, "•", *[v["status"] for v in records.values()])
    if r["poles"]:
        print("Особые точки или недостаточная точность •", *r["poles"])
    print("План •", *r["plan"]["selected"])
    print("Гарантированно различимы •", *r["plan"]["separated"])
    for pair, v in r["extension"].items():
        if v["status"] == "excluded":
            print(
                pair,
                "• различимы без верхних границ для",
                v["candidate"],
                "• неотрицательны",
                *v["nonnegative"],
            )
    for key, v in r.get("validation", {}).items():
        print(key, "• контроль •", v["status"])


def main(argv):
    from . import response_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "response",
        "Сравнение наблюдаемых каналов",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=response_lean,
    )
