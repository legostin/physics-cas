"""Recover two-way coupling, compare interventions and bound the return signal."""

import argparse
import json
import sys
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from . import lab
from .feedback_lean import LEMMAS, certificate
from .feedback_models import check
from .feedback_search import audit, export, observe, study
from .lean import verify
from .synthesis_lean import THEOREM


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"])
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def flow_source(r):
    return "".join(f"{key} = {json.dumps(value)}\n" for key, value in export(r).items())


def summary(r):
    if "echo" in r:
        e = r["echo"]
        if "best" in e:
            print("Шаг с наименьшей шириной", e["best"])
        if e["range"]:
            print("Сумма произведений", " … ".join(f"{float(Q(v)):.9g}" for v in e["range"]))
        print(
            {
                "positive": "Положительная",
                "negative": "Отрицательная",
                "unresolved": "Знак не установлен",
                "inconsistent": "Несовместимые границы",
            }[e["sign"]]
        )
        return
    if "conflict" in r["fit"]:
        print("Нет совместимой матрицы")
        return
    print("Возможных схем", sum(g["possible"] for g in r["graphs"]))
    print("Обязательные связи", ", ".join(r["necessary"]) or "нет")
    print(
        "Симметричная матрица", "исключена" if "conflict" in r["symmetric"]["fit"] else "допустима"
    )
    for name, item in r["entries"].items():
        print(" ", name, " … ".join(item["range"]))
    if modes := r["modes"]:
        for item in modes["rational"]:
            print("Координата", item["coordinate"], "• собственное значение", item["rate"])
    if d := r["plan"]:
        print("План", ", ".join(d["selected"]) or "без новых проб", "• диаметр", d["diameter"])
    for item in r["forecasts"]:
        onset = item["onset"]
        label = {
            "forced": f"первая ненулевая производная после вычитания свободного движения порядка {onset.get('order')}",
            "unresolved": "порядок отклика не установлен",
            "free": "точно свободное движение на выходе",
        }[onset["status"]]
        print(
            item["name"],
            " … ".join(f"{float(Q(v)):.10g}" for v in item["range"]),
            "• общая траектория" if item["invariant"] else "• внешние границы",
            "•",
            label,
        )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas feedback", description="Проверка связей между полями"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for action in ("audit", "replay", "resume"):
        mode.add_argument("--" + action, type=Path)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.read) != bool(a.resume):
        parser.error("Для --resume укажите --read")
    if a.audit and (a.emit or a.verify or a.json or a.export) or a.replay and a.json:
        parser.error("Для экспорта используйте --replay без --json")
    try:
        paths = {(a.model or a.audit or a.replay or a.resume).resolve()}
        for path, ext in ((a.json, ".json"), (a.emit, ".lean"), (a.export, ".toml")):
            if path:
                if path.resolve() in paths or path.suffix != ext:
                    parser.error("Проверьте путь для " + ext)
                paths.add(path.resolve())
        if a.audit:
            audit(json.loads(a.audit.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(a.replay)
            print("REPRODUCED")
        elif a.resume:
            r = observe(audit(json.loads(a.resume.read_text())), a.read)
        else:
            r = study(tomllib.loads(a.model.read_text()))
        summary(r)
        flow = flow_source(r) if a.export else None
        if a.emit or a.verify:
            source = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(source, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, source)
        if a.export:
            lab.write_file(a.export, flow)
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
        OverflowError,
    ) as exc:
        print(f"Ошибка feedback · {exc}", file=sys.stderr)
        return 1
