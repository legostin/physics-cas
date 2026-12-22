"""Search for shared equations of motion before revealing test measurements."""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from . import lab
from .lean import verify
from .repair_search import search
from .synthesis_lean import THEOREM
from .transport_diagnose import diagnose
from .transport_lean import LEMMAS, certificate
from .transport_models import check, read
from .transport_moments import analyze

FORMAT = "physics-cas/transport/1"


def formulas(fields, sub):
    return {str(name): str(sp.factor(expr.xreplace(sub))) for name, expr in fields.items()}


def study(spec, saved=None):
    p = read(spec)
    r = search(spec, p, saved)
    r["format"] = FORMAT
    r["propagated"] = formulas(p.states, {})
    for m in r["models"]:
        sub = dict.fromkeys(p.names, sp.Integer(0))
        for i, value in zip(m["ids"], m["training"]["point"], strict=True):
            sub[p.names[i]] = sp.Rational(value)
        m["solution"] = formulas(p.states, sub)
        m["dynamics"] = formulas(p.rates, sub)
    if not r["models"]:
        old = None if saved is None else saved["diagnosis"]
        check(saved is None or isinstance(old, dict))
        r["diagnosis"] = diagnose(p, spec, old)
    if "moments" in spec:
        r["moments"] = analyze(spec, p)
    return r


def audit(report):
    r = study(report["input"], report)
    check(lab.encode(report) == lab.encode(r), "Свидетельства не подтверждают отчёт transport")
    return r


def replay(path):
    recorded = json.loads(path.read_text())
    result = study(recorded["input"])
    check(lab.encode(recorded) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def observe(report, measurements):
    spec = deepcopy(report["input"])
    pending = {row[0]: row for row in spec.get("tests", []) if row[3] == "?"}
    for item in measurements:
        label, sep, value = item.partition("=")
        check(
            sep and label in pending and value != "?", "Ожидается скрытая точка в виде имя=значение"
        )
        pending.pop(label)[3] = value
    return study(spec)


def summary(r):
    for name, expr in r["propagated"].items():
        print(name, "=", expr)
    if not r["models"]:
        print("Общая динамика в указанном бюджете исключена")
        why = r["diagnosis"]
        if why["unrestricted"]:
            print("Расширение бюджета до всей библиотеки допускает решение")
        else:
            print(
                "Для противоречия достаточно", ", ".join(why["fields"]) or "каналов без уравнений"
            )
            print("Показания", ", ".join(why["contrast"]))
    else:
        print("Минимум параметров", r["minimum"], "• решений", len(r["models"]))
        for m in r["models"]:
            print(
                "  ",
                ", ".join(m["terms"]) or "без параметров",
                "• доля допуска",
                f"{float(Q(m['training']['scale'])):.6g}",
            )
            if m["joint"]:
                print(
                    "  Проверочные данные",
                    "исключают модель" if "conflict" in m["joint"] else "совместимы",
                )
        if r["plan"]["selected"]:
            print("Следующее измерение", r["plan"]["selected"])
    if moments := r.get("moments"):
        for index in moments["chain"]:
            item = moments["tests"][index]
            sign = "положительна" if item["direction"] == 1 else "отрицательна"
            print(
                "Производная взвешенной скорости",
                sign,
                "в некоторой точке",
                "…".join(item["interval"]),
            )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas transport", description="Поиск общей динамики в нескольких каналах"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for action in ("audit", "replay", "resume"):
        mode.add_argument("--" + action, type=Path)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.read) != bool(a.resume):
        parser.error("Для --resume укажите --read")
    if a.audit and (a.emit or a.verify or a.json) or a.replay and a.json:
        parser.error("Для экспорта используйте --replay без --json")
    try:
        paths = {(a.model or a.audit or a.replay or a.resume).resolve()}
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
        elif a.resume:
            r = observe(audit(json.loads(a.resume.read_text())), a.read)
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
        print(f"Ошибка transport · {exc}", file=sys.stderr)
        return 1
