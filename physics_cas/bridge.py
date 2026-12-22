"""Discover a common response with different local physical parameters."""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from . import lab
from .bridge_audit import audit
from .bridge_flow import export
from .bridge_lean import LEMMAS, certificate
from .bridge_models import check, read
from .bridge_predict import report
from .bridge_search import search
from .lean import verify
from .synthesis_lean import THEOREM


def study(spec):
    p = read(spec)
    return report(spec, p, *search(p))


def replay(path):
    r = json.loads(path.read_text())
    result = study(r["input"])
    check(lab.encode(r) == lab.encode(result), "Повторный расчёт расходится с отчётом")
    return result


def observe(result, measurements):
    spec = deepcopy(result["input"])
    for s in measurements:
        label, sep, value = s.partition("=")
        found = [
            (d, row)
            for d in spec["domain"]
            for row in d.get("probes", [])
            if d["name"] + "." + row[0] == label
        ]
        check(sep and len(found) == 1, "Укажите область.проба=значение")
        domain, row = found[0]
        domain["probes"].remove(row)
        domain["train"].append(row + [value])
    return study(spec)


def summary(r):
    if sep := r["separation"]:
        print("Разделимость при R^", sep["degree"], "≥", sep["ratio"], "цикл", sep["cycle"])
    print("Сочетаний", r["counts"]["combinations"], "допустимо", len(r["laws"]))
    law = r["best"]
    if not law:
        print("Нет решения с нужными знаками и размерностями")
        return
    print("Минимальный допуск", f"{float(Q(law['error'])):.8g}")
    if not r["laws"]:
        print("Ближайшая формула за пределом допуска")
    print(
        "Степень отклика", law["power"], "степень аргумента", law["exponent"], "C =", law["point"]
    )
    for name, m in law["maps"].items():
        print(name, m["expression"])
    if r["laws"]:
        chosen = r["laws"][0]
        trial = chosen["transfer"]
        if trial["rows"]:
            print("Перенос", trial["hits"], "из", len(trial["rows"]))
        for case in chosen.get("combined", []):
            if case["hits"] == len(case["rows"]):
                print("Совместные опыты прошли", case["weights"])
    if label := r["plan"]["selected"]:
        print(
            "Следующая проба",
            label,
            "в худшем случае останется",
            r["plan"]["options"][label]["worst"],
        )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas bridge", description="Поиск общих законов в разных переменных"
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("model", nargs="?", type=Path)
    for option in ("audit", "replay", "resume"):
        group.add_argument("--" + option, type=Path)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--law", type=int)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--radial")
    source.add_argument("--circular")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--reduced", type=Path)
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read):
        parser.error("Используйте --resume с --read")
    if a.audit and (a.emit or a.json or a.verify or a.export):
        parser.error("Для экспорта используйте --replay")
    if a.replay and a.json:
        parser.error("Повтор не записывает отчёт")
    if bool(a.export) != bool(a.radial or a.circular) or (
        (a.law is not None or a.reduced) and not a.export
    ):
        parser.error("Для экспорта нужны --export и один из --radial, --circular")
    try:
        inputs = {v.resolve() for v in (a.model, a.audit, a.resume, a.replay) if v}
        for path, suffix in (
            (a.json, ".json"),
            (a.emit, ".lean"),
            (a.export, ".toml"),
            (a.reduced, ".toml"),
        ):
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
            r = study(tomllib.loads(a.model.read_text()))
        summary(r)
        if a.export:
            check(a.law is not None or len(r["laws"]) == 1, "При нескольких решениях укажите --law")
            simple, raw = export(
                r, a.law or 0, (a.radial or a.circular).split(","), bool(a.circular)
            )
        if a.emit or a.verify:
            proof = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.export:
            lab.write_file(a.export, raw)
            if a.reduced:
                lab.write_file(a.reduced, simple)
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
    ) as exc:
        print(f"Ошибка bridge · {exc}", file=sys.stderr)
        return 1
