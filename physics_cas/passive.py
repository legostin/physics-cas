"""Passive identification from repeated samples with unknown launch states."""

import argparse
import json
import sys
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from . import lab
from .lean import verify
from .passive_lean import LEMMAS, certificate
from .passive_models import check
from .passive_search import audit, observe, study
from .synthesis_lean import THEOREM


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"])
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def summary(report):
    rank = report["rank"]
    for order, index in rank["best"].items():
        item = rank["trials"][index]
        print(
            "Размерность до",
            order,
            "• ошибка не меньше",
            f"{float(Q(item['lower'])):.9g}",
            "• сдвиги",
            *item["shifts"],
        )
    if rank["dimension_at_least"]:
        print("Необходимо состояний в линейной модели не менее", rank["dimension_at_least"])
    if w := report["wave"]:
        print(
            "Одна затухающая мода • достигнутая ошибка",
            f"{float(Q(w['upper'])):.9g}",
            "• в допуске" if w["inside"] else "• вне допуска",
        )
        for name, value in w["tests"].items():
            text = (
                "" if "inside" not in value else ("в допуске" if value["inside"] else "вне допуска")
            )
            print(" ", name, f"{float(Q(value['value'])):.9g}", text)
        if refined := w["fine"]:
            for key, title in [("training", "исходный участок"), ("future", "прогноз")]:
                if key in refined:
                    block = refined[key]
                    print(
                        "Частая сетка •",
                        title,
                        "• точек",
                        block["count"],
                        "• ошибка до",
                        f"{float(Q(block['upper'])):.10g}",
                        "• в допуске" if block["inside"] else "• вне допуска",
                    )
    labels = {"compatible": "совместима", "excluded": "исключена", "unresolved": "неопределённо"}
    for name, m in report["models"].items():
        print(name, "• обучение", labels[m["training"]["status"]])
        for key, target in m.get("predictions", {}).items():
            print(" ", key, " … ".join(f"{float(Q(x)):.9g}" for x in target["range"]))
        if "joint" in m:
            print("  с контрольными точками", labels[m["joint"]["status"]])
    for v in report["maps"]:
        print(
            v["source"],
            "→",
            v["target"],
            "• совпадение на всех шагах при номинальных матрицах",
            "• весь диапазон запусков" if v["covers_box"] else "• без проверки предела запусков",
        )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas passive", description="Связи по временным рядам"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for name in ("audit", "replay", "resume"):
        mode.add_argument("--" + name, type=Path)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--emit", type=Path)
    a = parser.parse_args(argv)
    if bool(a.read) != bool(a.resume):
        parser.error("Для --resume укажите --read")
    if (a.audit and (a.verify or a.emit or a.json)) or (a.replay and a.json):
        parser.error("Для генерации используйте --replay без --json")
    try:
        src = a.model or a.audit or a.replay or a.resume
        for path, ext in ((a.json, ".json"), (a.emit, ".lean")):
            if path and (path.resolve() == src.resolve() or path.suffix != ext):
                parser.error("Проверьте путь для " + ext)
        if a.audit:
            audit(json.loads(src.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(src)
            print("REPRODUCED")
        elif a.resume:
            r = observe(audit(json.loads(src.read_text())), a.read)
        else:
            r = study(tomllib.loads(src.read_text()))
        summary(r)
        if a.emit or a.verify:
            text = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(text, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, text)
        if a.json:
            lab.write_file(a.json, lab.encode(r))
        return 0
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        ArithmeticError,
        RuntimeError,
        AttributeError,
    ) as exc:
        print(f"Ошибка passive · {exc}", file=sys.stderr)
        return 1
