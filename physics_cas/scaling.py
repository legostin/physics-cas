"""Discover and challenge dimensioned implicit scaling laws."""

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
from .scaling_laws import generate, number, read, require
from .scaling_lean import LEMMAS, certificate
from .scaling_search import FORMAT, study
from .synthesis_lean import THEOREM


def replay(path):
    report = json.loads(path.read_text())
    require(isinstance(report, dict) and report.get("format") == FORMAT)
    new = study(report["input"], report.get("sample_text"))
    require(lab.encode(new) == lab.encode(report), "Повторный расчёт расходится с отчётом")
    return new


def follow(report, observations):
    spec = deepcopy(report["input"])
    p = read(spec)
    error = p.error
    opened = {r.name: r for r in p.pool}
    raw_pool = {r[0]: r for r in spec.pop("pool", [])}
    for step in report["tests"]:
        key = step["opened"]
        spec["train"].append([*raw_pool[key][:-1], list(map(str, opened[key].y))])
    for observation in observations:
        name, sep, s = observation.partition("=")
        found = [r for r in spec.get("probes", []) if r[0] == name]
        require(sep and len(found) == 1, "Задайте новую пробу в виде имя=показание")
        y = number(s)
        require(y > 0)
        raw = found[0]
        spec["probes"].remove(raw)
        spec["train"].append([*raw, [str(y / error), str(y * error)]])
    return study(spec, report.get("sample_text"))


def export(report, index, axis):
    """Lift one algebraic relation to the flow tangent to its level sets.
    The parameter along the curve has no assumed physical time direction.
    """
    p = read(report["input"])
    require(str(index) in report["all"]["ranges"], "Выберите совместимый номер закона")
    law = generate(p)[index]
    require(axis in p.variables[:-1], "Укажите изменяемый аргумент")
    j = p.variables.index(axis)
    require(law.powers[j] or law.base == j, "Закон не зависит от выбранного аргумента")
    coords = sp.symbols(p.variables)
    y = coords[-1]
    n, k = law.n, law.k
    b = coords[law.base] ** n if n else sp.Integer(0)
    top = y**n - b
    w = sp.prod(x**a for x, a in zip(coords[:-1], law.powers, strict=True))
    rates = [sp.Integer(0)] * len(coords)
    rates[j] = coords[j] * (k * top + n * b)
    rates[-1] = y * (law.powers[j] * top + (n * b if law.base == j else 0))
    terms = [y**k / w]
    if n:
        terms.append(y ** (k - n) * b / w)
    invariant = sum(terms[:1]) - sum(terms[1:])
    require(
        sp.cancel(sum(z * sp.diff(invariant, x) for z, x in zip(rates, coords, strict=True))) == 0
    )
    data = {
        "kind": "flow",
        "variables": list(p.variables),
        "rates": list(map(str, rates)),
        "degree": 0,
        "extra": list(map(str, terms)),
        "nonzero": list(p.variables),
    }
    lab.model(data, {})
    return "\n".join(f"{k} = {json.dumps(v)}" for k, v in data.items()) + "\n"


def summary(r):
    print("Формул", len(r["laws"]), "совместимы", len(r["all"]["ranges"]))
    for t in r["tests"]:
        print("Проверка", t["opened"], "осталось", len(t["remaining"]))
    for i, band in list(r["all"]["ranges"].items())[:20]:
        print(i, r["laws"][int(i)]["formula"], "C ≈", *(f"{float(Q(v)):.7g}" for v in band))
    threshold = r["threshold"]
    print("Минимальный множитель", threshold.get("fails", "≥ 1"), "…", threshold["through"])
    if r["next"]:
        plan = r["next"]
        opt = plan["options"][plan["selected"]]
        if opt["worst"][1] < len(r["all"]["ranges"]):
            print("Следующая проба", plan["selected"], "в худшем случае останется", opt["worst"])
        else:
            print("Нет пробы с гарантированным исключением модели")
    if "sample" in r:
        s = r["sample"]
        print(
            "Отдельные строки",
            s["count"],
            "наибольшее подтверждённое покрытие",
            max(v[0] for v in s["support"].values()),
            "претенденты",
            s["possible_best"],
        )


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas scaling", description="Поиск степенных законов и планирование проверок"
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("model", nargs="?", type=Path)
    group.add_argument("--replay", type=Path)
    group.add_argument("--audit", type=Path)
    group.add_argument("--resume", type=Path)
    parser.add_argument("--read", action="append", default=[])
    parser.add_argument("--sample", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--law", type=int)
    parser.add_argument("--axis")
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read) or (a.sample and not a.model):
        parser.error("Используйте --resume вместе с --read и --sample только с TOML")
    if a.audit and (a.emit or a.json or a.verify or a.export):
        parser.error("Для записи файлов используйте --replay")
    if a.replay and a.json:
        parser.error("При повторе нельзя перезаписывать отчёт")
    if not (bool(a.export) == (a.law is not None) == bool(a.axis)):
        parser.error("Для lab нужны --export, --law и --axis")
    for path, suffix in ((a.json, ".json"), (a.emit, ".lean"), (a.export, ".toml")):
        if path and (
            path.suffix != suffix
            or any(
                path.resolve() == p.resolve() for p in (a.model, a.sample, a.resume, a.replay) if p
            )
        ):
            parser.error("Проверьте выходной путь " + suffix)
    try:
        if a.audit:
            from .scaling_audit import audit

            audit(json.loads(a.audit.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            result = replay(a.replay)
            print("REPRODUCED")
        elif a.resume:
            result = follow(replay(a.resume), a.read)
        else:
            result = study(
                tomllib.loads(a.model.read_text()), a.sample.read_text() if a.sample else None
            )
        summary(result)
        if a.export:
            source = export(result, a.law, a.axis)
        if a.emit or a.verify:
            proof = certificate(result)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.export:
            lab.write_file(a.export, source)
        if a.json:
            lab.write_file(a.json, lab.encode(result))
        return 0
    except (
        OSError,
        ArithmeticError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        RuntimeError,
    ) as exc:
        print(f"Ошибка scaling · {exc}", file=sys.stderr)
        return 1
