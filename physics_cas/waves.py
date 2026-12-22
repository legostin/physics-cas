"""Infer spatial field equations, plan new preparations and test predictions."""

import argparse
import json
import sys
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from . import lab
from .bridge_models import num
from .drive_fit import old
from .drive_models import check
from .drive_search import serialize
from .lean import verify
from .linear_family import Family
from .synthesis_lean import THEOREM
from .waves_models import read
from .waves_plan import plan
from .waves_predict import assess, first_steps, forecast, grid_conflicts
from .waves_structure import analyze, q, symbol

FORMAT = "physics-cas/waves/1"


def study(spec, saved=None):
    p = read(spec)
    design = plan(p, old(saved, "plan"))
    check(
        "opened" not in spec or (p.opened and sorted(p.opened) == design["selected"]),
        "Прочитайте именно выбранные опыты",
    )
    check(
        "observed" not in spec or (p.observed and (p.opened or not design["selected"])),
        "Сначала откройте измерения из плана",
    )
    fit = Family(*p.training(), p.error, p.denominator, old(saved, "family"))
    r = {"format": FORMAT, "input": spec, "plan": design, "family": fit.result}
    r["grid_conflicts"] = grid_conflicts(p)
    if p.observed:
        r["joint_first_steps"] = first_steps(p, old(saved, "joint_first_steps"))
    if fit.feasible:
        r["structure"] = analyze(p, fit, spec.get("references", {}))
        r["forecasts"] = {k: forecast(p, t, fit) for k, t in p.tests.items()}
        r["validation"] = {k: assess(r["forecasts"][k], v, p.error) for k, v in p.observed.items()}
    else:
        check(not p.observed, "Нет совместимой модели для прогноза")
    return r


def audit(report):
    r = study(report["input"], report)
    check(lab.encode(r) == lab.encode(report), "Не подтверждено свидетельство waves")
    return r


def replay(path):
    report = json.loads(path.read_text())
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Повторный расчёт расходится с отчётом")
    return r


def observe(r, values):
    audit(r)
    spec = r["input"]
    check(isinstance(values, dict) and set(values) in ({"opened"}, {"observed"}))
    if "opened" in values:
        check("opened" not in spec and "observed" not in spec)
        updated = spec | values
    else:
        previous = spec.get("observed", {})
        extra = values["observed"]
        check(extra and not set(previous) & set(extra))
        updated = spec | {"observed": previous | extra}
    new = study(updated)
    check(new["plan"] == r["plan"])
    if "observed" in values:
        check(all(new[k] == r[k] for k in ("forecasts", "family", "structure")))
    return new


def export(r, mode):
    check(
        mode > 0 and "structure" in r, "Для экспорта задайте положительную моду совместимой модели"
    )
    p = read(r["input"])
    coeff = sp.Matrix([list(map(Q, v["representative"])) for v in r["family"]["outputs"]])
    n = p.size
    mats = [coeff[:, i : i + n] for i in range(0, p.width, n)]
    K = symbol(mats, p.terms).subs(q, mode)
    x = sp.Matrix(sp.symbols(f"x0:{n}"))
    v = sp.Matrix(sp.symbols(f"v0:{n}"))
    return {
        "kind": "flow",
        "variables": list(map(str, [*x, *v])),
        "rates": list(map(str, [*v, *(-K * x)])),
        "degree": 2,
    }


def summary(r):
    p = read(r["input"])
    f = r["family"]
    print("Ранг", f["rank"], "из", p.width)
    if r["plan"]["selected"] and not p.opened:
        print("План •", *r["plan"]["selected"])
    if r["grid_conflicts"]:
        print("Показания исключают общий отклик, зависящий только от q")
    if not f["compatible"]:
        print("Семейство исключено")
        return
    s = r["structure"]
    print("Пример в пределе нулевого шага сетки •", s["continuum"])
    if s["noncommuting"]:
        print("Общий постоянный базис независимых полей исключён")
    if "mass" in s["action"]:
        print("Симметризатор примера при q > 0 •", s["action"]["mass"])
    for name, item in r["forecasts"].items():
        print(name, "•", r["validation"].get(name, item)["status"])
    if "joint_first_steps" in r and not r["joint_first_steps"]["compatible"]:
        print("Общее уравнение исключено уже по первым отсчётам")


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas waves", description="Поиск пространственных уравнений полей"
    )
    sources = parser.add_mutually_exclusive_group(required=True)
    sources.add_argument("model", nargs="?", type=Path)
    for flag in ("replay", "resume", "audit"):
        sources.add_argument("--" + flag, type=Path)
    for flag in ("json", "emit", "export", "read"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--mode", type=num)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args(argv)
    if bool(a.resume) != bool(a.read) or (a.mode is None) != (a.export is None):
        parser.error("Используйте --resume с --read и --mode с --export")
    if (a.audit and (a.json or a.verify or a.emit or a.export)) or (a.replay and a.json):
        parser.error("Для генерации используйте --replay без --json")
    try:
        src = a.model or a.audit or a.resume or a.replay
        inputs = {p.resolve() for p in (src, a.read) if p}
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
            r = observe(json.loads(src.read_text()), tomllib.loads(a.read.read_text()))
        else:
            r = study(tomllib.loads(src.read_text()))
        summary(r)
        if a.export:
            data = serialize(export(r, a.mode))
        if a.verify or a.emit:
            from .waves_lean import LEMMAS, certificate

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
        print(f"Ошибка waves · {exc}", file=sys.stderr)
        return 1
