"""Recover reciprocal driven systems and design a discriminating campaign."""

import argparse
import json
import sys
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from . import lab
from .drive_lean import LEMMAS, certificate
from .drive_models import check
from .drive_search import audit, design_input, observe, serialize, study
from .lean import verify
from .synthesis_lean import THEOREM


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"])
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def summary(report):
    for item in report["equivalence"]["pairs"]:
        if item["kind"] != "distinct":
            print(
                item["left"],
                "и",
                item["right"],
                "•",
                "одинаковый отклик"
                if item["kind"] == "equal"
                else "общий скалярный множитель между откликами",
            )
    if v := report["visible"]:
        print(
            "Модель только с видимыми полями • нижняя граница ошибки",
            f"{float(Q(v['lower'])):.10g}",
            "• исключена" if v["excluded"] else "• вопрос открыт",
        )
    for key, entry in report["inverse"].items():
        print(key, "• обратная задача по центральным значениям", entry["status"])
        for candidate in entry.get("actions", []):
            a = candidate["model"]
            print(
                " ",
                a["name"],
                "• полей",
                len(a["mass"]),
                "• lag",
                a["lag"],
                "• совместима" if candidate["fit"]["compatible"] else "• исключена",
            )
        if entry.get("synthesis", {}).get("other_real_roots", 0):
            print("  Остались нерациональные корни для проверки")
    if plan := report["plan"]:
        print(
            "План",
            ", ".join(plan["selected"]),
            "• порог",
            plan["threshold"],
            "• различает все классы" if plan["guaranteed"] else "• полной гарантии нет",
        )
    for name, result in report["fits"].items():
        print(
            name,
            "• ошибка",
            f"{float(Q(result['error'])):.10g}",
            "• совместима" if result["compatible"] else "• исключена",
        )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas drive", description="Связи полей при неизвестном импульсе"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for flag in ("audit", "replay", "resume"):
        mode.add_argument("--" + flag, type=Path)
    for flag in ("json", "emit", "read", "design", "export"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--group")
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.read) != bool(a.resume):
        parser.error("Для --resume укажите файл --read")
    if bool(a.design) != bool(a.export) or a.group and not a.design:
        parser.error("Для экспорта укажите --design и --export")
    if a.audit and (a.emit or a.verify or a.json or a.design) or a.replay and a.json:
        parser.error("Для генерации используйте --replay без --json")
    try:
        src = a.model or a.audit or a.replay or a.resume
        inputs = {path.resolve() for path in (src, a.read, a.design) if path}
        for path, suffix in ((a.emit, ".lean"), (a.json, ".json"), (a.export, ".toml")):
            if path and (path.resolve() in inputs or path.suffix != suffix):
                parser.error("Проверьте путь для " + suffix)
        if a.audit:
            audit(json.loads(src.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(src)
            print("REPRODUCED")
        elif a.resume:
            readings = tomllib.loads(a.read.read_text())
            check(set(readings) == {"data"})
            r = observe(audit(json.loads(src.read_text())), readings["data"])
        else:
            r = study(tomllib.loads(src.read_text()))
        summary(r)
        if a.design:
            setup = tomllib.loads(a.design.read_text())
            output = serialize(design_input(r, setup, a.group))
        if a.emit or a.verify:
            text = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(text, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, text)
        if a.export:
            lab.write_file(a.export, output)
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
        print(f"Ошибка drive · {exc}", file=sys.stderr)
        return 1
