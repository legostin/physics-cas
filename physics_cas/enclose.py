"""Recover families of model coefficients from intervals, with independent witnesses."""

import argparse
import json
import sys
import tomllib
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path

from . import lab
from .drive_fit import old
from .drive_models import check, integer, read
from .drive_search import serialize
from .enclose_distance import distance_study
from .enclose_drive import Campaign, infer
from .enclose_family import classify
from .enclose_linear import System, compile_law
from .enclose_plan import open_test, plan
from .lean import verify
from .synthesis_lean import THEOREM

FORMAT = "physics-cas/enclose/1"


def law(data, saved):
    system = compile_law({k: v for k, v in data.items() if k != "terms"})
    if "terms" not in data:
        return {"linear": system.solve(old(saved, "linear"))}
    n = system.size
    limit = integer(data["terms"], 1, n)
    check(sum(comb(n, k) for k in range(1, limit + 1)) <= 160, "Слишком много подмножеств")
    trials = []
    for k in range(1, limit + 1):
        for tup in combinations(range(n), k):
            cols = list(tup) + [n]
            m = System(
                [system.names[i] for i in tup],
                system.center[:, cols],
                [e[:, cols] for e in system.errors],
            )
            row = m.solve(old(saved, "trials", len(trials)))
            trials.append(row)
    feasible = [
        i for i, r in enumerate(trials) if "minimax" in r and Q(r["minimax"]["distance"]) <= 1
    ]
    unresolved = [
        i for i, r in enumerate(trials) if r["status"] != "excluded" and i not in feasible
    ]
    return {"trials": trials, "feasible": feasible, "unresolved": unresolved}


def study(spec, saved=None):
    check(isinstance(spec, dict))
    r = {"input": spec, "format": FORMAT}
    if "distances" in spec:
        return r | {"bracket": distance_study(spec)}
    if "runs" not in spec:
        return r | law(spec, saved)
    p = Campaign.read(spec)
    systems = infer(p, old(saved, "systems"))
    classes = classify(p, systems, spec.get("denominator", 64), old(saved, "classes"))
    r.update(systems=systems, classes=classes)
    if "probes" in spec:
        r["plan"] = plan(spec["probes"], classes)
    if "opened" in spec:
        check("plan" in r)
        r["test"] = open_test(spec["probes"], classes, r["plan"], spec["opened"])
    return r


def audit(report):
    r = study(report["input"], report)
    check(lab.encode(r) == lab.encode(report), "Не подтверждено свидетельство enclose")
    return r


def replay(path):
    report = json.loads(path.read_text())
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Повторный расчёт расходится с отчётом")
    return r


def observe(r, opened):
    check("plan" in r and "test" not in r, "Нужен план до открытия измерения")
    t = study(r["input"] | {"opened": opened})
    check(t["plan"] == r["plan"] and t["classes"] == r["classes"])
    return t


def export(r, template):
    check(
        "classes" in r and "data" not in template and template["channels"] == r["input"]["channels"]
    )
    check("test" not in r, "Экспортируйте кандидатов до открытия нового опыта")
    c = r["classes"]
    models = [a["witness"]["model"] for a in [c["visible"], *c["families"]] if a.get("witness")]
    check(models, "Не найдено проверенных представителей")
    spec = template | {"models": template.get("models", []) + models}
    read(spec)
    return spec


def summary(r):
    if "bracket" in r:
        b = r["bracket"]
        if b["status"] != "bracketed":
            print("Границы не установлены")
            return
        print(
            "Совместимые пары на верхней границе",
            [t["powers"] for t in b["upper"]["trials"] if t["status"] == "witness"],
        )
        print(
            "Множитель допуска •",
            float(Q(b["lower"]["factor"])),
            "< k ≤",
            float(Q(b["upper"]["factor"])),
        )
    for row in r.get("trials", [r["linear"]] if "linear" in r else []):
        if "minimax" in row:
            k = Q(row["minimax"]["distance"])
            print(
                *row["names"],
                "• совместимо" if k <= 1 else "• исключено",
                "• относительная невязка",
                f"{float(k):.8g}",
            )
        else:
            print(*row["names"], "•", row["status"])
        if "linear" in r and row["status"] == "outer":
            for k, v in row["ranges"].items():
                print(k, *v)
    if "classes" in r:
        c = r["classes"]
        print("Видимая модель •", c["visible"]["status"], "• скрытая •", c["hidden"])
        for f in c["families"]:
            print(
                f["name"],
                "• k",
                *f["ranges"]["k"],
                "• есть пример" if f["witness"] else "• только внешняя оценка",
            )
        if "plan" in r:
            p = r["plan"]
            print("План •", p.get("selected", "—"), p["status"], p.get("threshold", ""))
        if "test" in r:
            for k, v in r["test"]["results"].items():
                print(k, "•", v["status"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas enclose", description="Поиск уравнений с интервальными данными"
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("model", nargs="?", type=Path)
    for flag in ("replay", "resume", "audit"):
        mode.add_argument("--" + flag, type=Path)
    for flag in ("json", "emit", "design", "export", "read"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read) or bool(a.design) != bool(a.export):
        parser.error("Используйте --resume с --read и --design с --export")
    if (a.audit and (a.json or a.verify or a.emit or a.export)) or (a.replay and a.json):
        parser.error("Для генерации используйте --replay без --json")
    try:
        src = a.model or a.audit or a.resume or a.replay
        inputs = {p.resolve() for p in (src, a.read, a.design) if p}
        for path, suffix in ((a.json, ".json"), (a.emit, ".lean"), (a.export, ".toml")):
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
        if a.design:
            data = serialize(export(r, tomllib.loads(a.design.read_text())))
        if a.verify or a.emit:
            from .enclose_lean import LEMMAS, certificate

            proof = certificate(r)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.export:
            lab.write_file(a.export, data)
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
        print(f"Ошибка enclose · {exc}", file=sys.stderr)
        return 1
