"""Compare shape classes and test hidden measurements."""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from pathlib import Path

from . import lab
from .lean import verify
from .profile_lean import LEMMAS, certificate
from .profile_models import check
from .profile_search import audit, study
from .synthesis_lean import THEOREM


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"])
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def observe(report, measurements):
    spec = deepcopy(report["input"])
    pending = {r[0]: r for r in spec.get("tests", []) if r[2] == "?"}
    for item in measurements:
        key, sep, value = item.partition("=")
        check(sep and key in pending, "Нужна скрытая точка в виде имя=низ,верх[,вес]")
        row = pending.pop(key)
        parts = value.split(",")
        check(1 <= len(parts) <= 3)
        row[2] = parts[0] if len(parts) == 1 else parts[:2]
        if len(parts) == 3:
            row[3] = parts[2]
    return study(spec)


def isolate(report, shape, *, joint=False):
    """Retain an inclusion-minimal set of readings forcing the same tolerance.

    Keep the calibration domain fixed. Start with the support of an exact
    bound. Once deleting a row lowers the minimum, deleting more rows can
    never make that row redundant. This is not minimum cardinality.
    """
    key = str(shape)
    check(key in report["models"], "Выберите класс из отчёта")
    fit = report["models"][key]["joint" if joint else "train"]
    check(fit and fit["support"], "Нет границы по наблюдениям для выделения")
    inputs = deepcopy(report["input"])
    rows = inputs["data"]
    if joint:
        rows.extend(row for row in inputs.get("tests", []) if row[2] != "?")
    inputs["tests"] = []
    inputs["shapes"] = [s for s in inputs["shapes"] if str(s) == key]
    if fit["value"] is None:
        empty = study(inputs | {"data": [["blank", "1", "0", "0"]]})
        check(empty["models"][key]["train"]["value"] is not None, "Несовместима сама калибровка")
    support = [row for row in rows if row[0] in fit["support"]]

    def matches(r):
        return r["models"][key]["train"]["value"] == fit["value"]

    result = study(inputs | {"data": support})
    check(matches(result), "Не воспроизводится граница на указанных строках")
    for row in tuple(support):
        if len(support) == 1:
            break
        subset = [r for r in support if r[0] != row[0]]
        candidate = study(inputs | {"data": subset})
        if matches(candidate):
            result = candidate
            support = subset
    return result


def summary(r):
    for shape, m in r["models"].items():
        print(
            shape,
            "• минимальный допуск",
            m["train"]["value"] or "∞",
            "• допустим" if m["active"] else "• исключён",
        )
        if m["train"]["support"]:
            print("  Границу дают", ", ".join(m["train"]["support"]))
        for pred in m["predictions"]:
            l, h = pred["range"]
            print(
                " ",
                pred["name"],
                l,
                "…",
                h or "∞",
                {True: "пересечение", False: "промах", None: "скрыто"}[pred["overlap"]],
            )
        if m["joint"]:
            print(" Совместно", "допустимо" if m["compatible"] else "исключено")


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas profile", description="Сравнение профилей по интервальным измерениям"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for action in ("audit", "replay", "resume", "isolate"):
        mode.add_argument("--" + action, type=Path)
    parser.add_argument("--shape")
    parser.add_argument("--joint", action="store_true")
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.isolate) != bool(a.shape) or a.joint and not a.isolate:
        parser.error("Для --isolate укажите --shape и при необходимости --joint")
    if bool(a.read) != bool(a.resume):
        parser.error("Для --resume укажите --read")
    if a.audit and (a.emit or a.verify or a.json) or a.replay and a.json:
        parser.error("Для экспорта используйте --replay без --json")
    try:
        paths = {(a.model or a.audit or a.replay or a.resume or a.isolate).resolve()}
        for path, ext in ((a.json, ".json"), (a.emit, ".lean")):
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
        elif a.isolate:
            r = isolate(audit(json.loads(a.isolate.read_text())), a.shape, joint=a.joint)
        elif a.resume:
            r = observe(replay(a.resume), a.read)
        else:
            r = study(tomllib.loads(a.model.read_text()))
        summary(r)
        if a.emit or a.verify:
            source = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(source, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, source)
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
        print(f"Ошибка profile · {exc}", file=sys.stderr)
        return 1
