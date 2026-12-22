"""Cross-system tests with calibration shared across each system's observations."""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from . import lab
from .lean import verify
from .scaling_laws import require
from .synthesis_lean import THEOREM
from .universal_audit import audit, verify_curve
from .universal_lean import LEMMAS, certificate
from .universal_search import FORMAT, MODES, parse, run


def replay(path):
    report = json.loads(path.read_text())
    require(isinstance(report, dict) and report.get("format") == FORMAT)
    new = run(report["input"])
    require(lab.encode(new) == lab.encode(report), "Повторный расчёт расходится с отчётом")
    return new


def selected(report, mode):
    i = report["selection"][mode]["winner"]
    return i, report["details"][str(i)][mode]["point"] if i is not None else None


def transfer(report, target):
    spec = deepcopy(report["input"])
    require(isinstance(target, dict) and set(target) == {"variables", "units", "system"})
    require(
        all(target[k] == spec[k] for k in ("variables", "units")), "Нужны те же величины и единицы"
    )
    extra = target["system"]
    require(
        isinstance(extra, list)
        and extra
        and all(isinstance(s, dict) and s.get("part") == "test" for s in extra),
        "Для переноса задайте только новые проверочные системы",
    )
    spec["system"].extend(deepcopy(extra))
    result = run(spec)
    for mode in MODES:
        require(
            selected(report, mode) == selected(result, mode), "Изменился закон или его коэффициент"
        )
    return result


def curve_csv(report, mode):
    require(mode in report["shapes"], "Эта проверка формы отсутствует в отчёте")
    p, _, systems = parse(report["input"])
    gains = {int(i): Q(d) for i, d in report["shapes"][mode]["gains"].items()}
    values = verify_curve(systems, p.factor, mode, gains)
    return "x,f\n" + "".join(f"{x},{y}\n" for x, y in sorted(values.items()))


def summary(report):
    systems = report["input"]["system"]
    count = sum(s["part"] == "train" for s in systems)
    print("Формул", len(report["laws"]), "систем", len(systems))
    for mode in MODES:
        i, point = selected(report, mode)
        if i is None:
            print(mode, "нет совместимых обучающих систем")
            continue
        law = report["laws"][i]
        stats = law[mode]
        print(mode, i, law["formula"], f"C^{law['degree']} = {point}")
        print(
            "Обучение",
            f"{stats['train']}/{count}",
            "перенос",
            f"{stats['frozen']}/{len(systems) - count}"
            if count < len(systems)
            else "нет проверочных систем",
            "после подбора C на проверке",
            stats["refit"],
            "все системы при общем C",
            stats["joint"],
        )
    for mode, item in report["shapes"].items():
        print(mode, "оптимум по всем системам", item["size"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas universal", description="Проверка переноса закона между системами"
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("model", nargs="?", type=Path)
    for name in ("audit", "replay", "transfer"):
        group.add_argument("--" + name, type=Path)
    parser.add_argument("--target", type=Path)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--curve", choices=("monotone", "bounded", "baseline"))
    parser.add_argument("--csv", type=Path)
    a = parser.parse_args(argv)
    if bool(a.transfer) != bool(a.target) or bool(a.csv) != bool(a.curve):
        parser.error("Используйте --transfer с --target и --curve с --csv")
    if a.audit and (a.verify or a.csv or a.json or a.emit):
        parser.error("Для экспорта используйте --replay")
    if a.replay and a.json:
        parser.error("При повторе нельзя перезаписывать отчёт")
    try:
        inputs = {p.resolve() for p in (a.model, a.audit, a.replay, a.transfer, a.target) if p}
        for path, suffix in ((a.json, ".json"), (a.emit, ".lean"), (a.csv, ".csv")):
            if path and (path.resolve() in inputs or path.suffix != suffix):
                parser.error("Проверьте выходной путь " + suffix)
            if path:
                inputs.add(path.resolve())
        if a.audit:
            audit(json.loads(a.audit.read_text()))
            print("CERTIFICATES_CHECKED")
            return 0
        if a.replay:
            result = replay(a.replay)
            print("REPRODUCED")
        elif a.transfer:
            result = transfer(replay(a.transfer), tomllib.loads(a.target.read_text()))
        else:
            result = run(tomllib.loads(a.model.read_text()))
        summary(result)
        if a.csv:
            csv = curve_csv(result, a.curve)
        if a.verify or a.emit:
            proof = certificate(result)
            if a.verify:
                print("LEAN_VERIFIED", verify(proof, theorem=THEOREM, also=LEMMAS))
            if a.emit:
                lab.write_file(a.emit, proof)
        if a.json:
            lab.write_file(a.json, lab.encode(result))
        if a.csv:
            lab.write_file(a.csv, csv)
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
        print(f"Ошибка universal · {exc}", file=sys.stderr)
        return 1
