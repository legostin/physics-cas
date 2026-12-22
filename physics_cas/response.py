"""Match theories after specifying physical sources and observables."""

import argparse
import json
import sys
import tomllib
from pathlib import Path

from . import lab
from .drive_models import check
from .lean import verify
from .response_search import audit, observe, study
from .synthesis_lean import THEOREM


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
    parser = argparse.ArgumentParser(
        prog="physics_cas response", description="Сравнение наблюдаемых каналов"
    )
    sources = parser.add_mutually_exclusive_group(required=True)
    sources.add_argument("model", nargs="?", type=Path)
    for flag in ("replay", "resume", "audit"):
        sources.add_argument("--" + flag, type=Path)
    for flag in ("json", "emit", "read"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read):
        parser.error("Используйте --resume с --read")
    if (a.audit and (a.json or a.verify or a.emit)) or (a.replay and a.json):
        parser.error("Для генерации используйте --replay без --json")
    try:
        src = a.model or a.audit or a.resume or a.replay
        inputs = {p.resolve() for p in (src, a.read) if p}
        for path, suffix in ((a.json, ".json"), (a.emit, ".lean")):
            if path and (path.resolve() in inputs or path.suffix != suffix):
                parser.error("Проверьте выходной файл " + suffix)
        if a.audit:
            audit(json.loads(src.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            r = replay(src)
            print("REPRODUCED")
        elif a.resume:
            r = observe(audit(json.loads(src.read_text())), tomllib.loads(a.read.read_text()))
        else:
            r = study(tomllib.loads(src.read_text()))
        summary(r)
        if a.verify or a.emit:
            from .response_lean import LEMMAS, certificate

            proof = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.json:
            lab.write_file(a.json, lab.encode(r))
        return 0
    except (
        OSError,
        ValueError,
        TypeError,
        LookupError,
        ArithmeticError,
        RuntimeError,
        AttributeError,
    ) as exc:
        print(f"Ошибка response · {exc}", file=sys.stderr)
        return 1
