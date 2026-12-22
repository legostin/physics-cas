"""Instrument-aware comparison of frequency-domain models."""

import json

from . import lab
from .drive_models import check
from .power_search import audit, observe, study


def replay(path):
    saved = json.loads(path.read_text())
    r = study(saved["input"])
    check(lab.encode(r) == lab.encode(saved), "Повторный расчёт отличается от отчёта")
    return r


def summary(r):
    for key, m in r["models"].items():
        print(
            key,
            "•",
            r["training"][key]["status"],
            "•",
            "N =",
            m["numerator_w"],
            "• D =",
            m["determinant_w"],
        )
    for pair, records in r["structure"].items():
        for mode, item in records.items():
            if item["identity"]:
                print(pair, "•", mode, "• тождественное совпадение на общей регулярной области")
            for q, row in item["slices"].items():
                if row["status"] == "separated":
                    print(pair, "•", mode, "• q =", q, "• достаточно точных частот", row["count"])
    if r["poles"]:
        print("Не исключена сингулярность •", *r["poles"])
    print("План •", *r["plan"]["selected"])
    print("Гарантированно различимы •", *r["plan"]["separated"])
    for pair, v in r["contrasts"].items():
        print(pair, "• положительный знак у первой модели •", v["weights"])
    for key, v in r.get("validation", {}).items():
        print(key, "• контроль •", v["status"])


def main(argv):
    from . import power_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "power",
        "Сравнение откликов с потерей фазы",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=power_lean,
    )
