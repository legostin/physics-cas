"""Find the sparsest dimensionally allowed repair of a frozen equation."""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from pathlib import Path

from . import lab
from .lean import verify
from .repair_lean import LEMMAS, certificate
from .repair_metric import export, reconstruct
from .repair_models import check
from .repair_search import run
from .synthesis_lean import THEOREM


def study(spec, metric=None):
    result = run(spec)
    if metric is not None:
        result["metric"] = reconstruct(result, metric)
    return result


def audit(report):
    fresh = run(report["input"], report)
    if "metric" in report:
        fresh["metric"] = reconstruct(fresh, report["metric"]["coordinates"])
    check(lab.encode(fresh) == lab.encode(report), "Сертификаты не подтверждают отчёт")
    return fresh


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"], recorded.get("metric", {}).get("coordinates"))
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def observe(report, measurements):
    """Reveal a stored holdout without refitting or moving it to training."""
    data = deepcopy(report["input"])
    hidden = {
        g["name"] + "." + v[0]: v
        for g in data["series"]
        if g["part"] == "test"
        for v in g["rows"]
        if v[-2] == "?"
    }
    for request in measurements:
        label, sep, value = request.partition("=")
        check(
            sep and label in hidden and value != "?", "Ожидается скрытая строка серия.имя=значение"
        )
        hidden.pop(label)[-2] = value
    return study(data, report.get("metric", {}).get("coordinates"))


def summary(r):
    print("Слагаемых в библиотеке", len(r["library"]))
    if r["forced"]:
        print("Обязательны", ", ".join(r["library"][int(j)] for j in r["forced"]))
    if not r["models"]:
        print("В заданном бюджете поправки нет")
        return
    print("Минимум", r["minimum"], "• вариантов", len(r["models"]))
    if chosen := r["plan"]["selected"]:
        print(
            "Самый различающий тест",
            chosen,
            "• в худшем случае останется",
            r["plan"]["options"][chosen]["worst"],
        )
    for m in r["models"]:
        print(
            " + ".join(
                f"({c})*{x}" for x, c in zip(m["terms"], m["training"]["point"], strict=True)
            )
            or "0"
        )
        if m["joint"]:
            print(
                "  Прогноз",
                m["hits"],
                "из",
                sum(x["observed"] is not None for x in m["predictions"]),
                "• общие коэффициенты",
                "невозможны" if "conflict" in m["joint"] else "возможны",
            )
    if metric := r.get("metric"):
        print("Кандидат f =", metric["candidate"])
        print("Остаток", metric["defect"], "• совместимость", metric["compatible"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas repair", description="Поиск минимальных поправок к уравнению"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    mode.add_argument("--audit", type=Path)
    mode.add_argument("--replay", type=Path)
    mode.add_argument("--resume", type=Path)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--metric", nargs=2, metavar=("U", "B"))
    parser.add_argument("--export", type=Path)
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read):
        parser.error("Используйте --resume с --read")
    if a.audit and (a.emit or a.verify or a.export):
        parser.error("Для экспорта используйте --replay")
    if (not a.model and a.metric) or (a.json and not (a.model or a.resume)):
        parser.error("Проверьте совместимость --metric и --json с режимом запуска")
    try:
        inputs = {(a.model or a.audit or a.replay or a.resume).resolve()}
        for path, suffix in ((a.json, ".json"), (a.emit, ".lean"), (a.export, ".toml")):
            if path:
                if path.resolve() in inputs or path.suffix != suffix:
                    parser.error("Проверьте путь для " + suffix)
                inputs.add(path.resolve())
        if a.audit:
            audit(json.loads(a.audit.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(a.replay)
            print("REPRODUCED")
        elif a.resume:
            r = observe(replay(a.resume), a.read)
        else:
            r = study(tomllib.loads(a.model.read_text()), a.metric)
        summary(r)
        if a.export:
            check("metric" in r, "Для экспорта укажите --metric U B")
            source = export(r)
            lab.experiment(tomllib.loads(source))
        if a.emit or a.verify:
            proof = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.export:
            lab.write_file(a.export, source)
        if a.json:
            lab.write_file(a.json, lab.encode(r))
        return 0
    except (
        OSError,
        ValueError,
        ArithmeticError,
        KeyError,
        TypeError,
        IndexError,
        RuntimeError,
        AttributeError,
    ) as exc:
        print(f"Ошибка repair · {exc}", file=sys.stderr)
        return 1
