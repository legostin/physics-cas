"""Command line interface for model synthesis, replay and exporting ODEs."""

import argparse
import json
import sys
import tomllib
from copy import deepcopy
from pathlib import Path

from . import lab
from .lean import verify
from .library import _number, compile_library
from .synthesis import FORMAT, synthesize
from .synthesis_lean import THEOREM, generate


def observe(data, readings):
    """Turn specified prospective probes into observations without changing the source."""
    data = deepcopy(data)
    for reading in readings:
        name, separator, value = reading.rpartition("=")
        probes = data.get("probe", [])
        if (
            not isinstance(probes, list)
            or not all(isinstance(p, dict) for p in probes)
            or not isinstance(data.get("observation", []), list)
        ):
            raise ValueError("Нужны массивы таблиц для измерений")
        matches = [p for p in probes if p.get("name") == name]
        if separator != "=" or len(matches) != 1:
            raise ValueError("Укажите имя отдельной пробы и её результат в виде имя=значение")
        probe = matches[0]
        probes.remove(probe)
        center = _number(value)
        tol = _number(probe.pop("tolerance", "0"))
        if tol < 0:
            raise ValueError("Отрицательная погрешность")
        probe["interval"] = [str(center - tol), str(center + tol)]
        data.setdefault("observation", []).append(probe)
    return data


def export_model(report, index=None, degree=0, extra=(), *, action_degree=None, action_extra=()):
    """Only point-identified flows are eligible for downstream experiments."""
    data = report["input"]
    if data.get("kind") != "flow" or report["status"] != "COMPATIBLE":
        raise ValueError("Для экспорта нужна совместимая модель движения")
    if index is not None and not 1 <= index <= len(report["minimal"]):
        raise ValueError("Нет такого номера минимальной модели")
    model = report["full"] if index is None else report["minimal"][index - 1]
    if not model["identified"]:
        raise ValueError("Коэффициенты не определены однозначно. Нужны дополнительные измерения")
    spec = {
        k: data[k] for k in ("kind", "variables", "parameters", "radius", "conserve") if k in data
    }
    spec["rates"] = [model["law_at_point"][key] for key in data["variables"]]
    spec["degree"] = degree
    spec["extra"] = list(extra)
    # Keep the original library domain even when the fitted rate simplifies.
    lib = compile_library(data)
    spec["nonzero"] = [str(lib.state.compact(g)) for g in lib.guards]
    source = "\n".join(f"{key} = {json.dumps(value)}" for key, value in spec.items()) + "\n"
    if action_extra and action_degree is None:
        raise ValueError("Укажите --action-degree для вариационного поиска")
    if action_degree is not None:
        if type(action_degree) is not int or not 0 <= action_degree <= 8:
            raise ValueError("Степень действия от 0 до 8")
        source += (
            f"\n[action]\ndegree = {action_degree}\nextra = {json.dumps(list(action_extra))}\n"
        )
    flow, _, _, conserved, _, _ = lab.model(tomllib.loads(source), {})
    if action_degree is not None:
        from .expressions import Expressions, symbols

        Expressions(
            flow.state.variables + symbols(spec.get("parameters", [])),
            symbols(spec.get("radius", [])),
        ).vector(list(action_extra))
    fitted = dict(zip(model["support"], map(_number, model["point"]), strict=True))
    point = tuple(fitted.get(name, 0) for name in lib.names)
    if any(not flow.state.zero(a - b) for a, b in zip(flow.rates, lib.rates(point), strict=True)):
        raise ArithmeticError("Экспорт изменил динамику")
    if any(not flow.state.zero(flow.derivative(e)) for e in conserved):
        raise ArithmeticError("Экспорт нарушил ограничение сохранения")
    return source


def replay(path):
    recorded = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(recorded, dict) or recorded.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    run = synthesize(recorded.get("input"))
    if lab.encode(run.report) != lab.encode(recorded):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return run


def display(report):
    print(report["status"], report.get("reason", ""))
    if report["status"] != "COMPATIBLE":
        return
    counts = report["supports"]
    print(f"Совместимы {counts['compatible']} из {counts['total']} наборов разрешённых слагаемых")
    print("Границы в полном семействе")
    for name, (lo, hi) in zip(report["coefficients"], report["full"]["coefficient_ranges"]):
        print(" ", name, "не ограничен" if lo is None else f"[{lo}, {hi}]")
    print("Минимальные наборы")
    for i, m in enumerate(report["minimal"], 1):
        print(f"  {i}.", ", ".join(m["support"]) or "базовая модель")
        if m["identified"]:
            print("    ", ", ".join(f"{k} = {v}" for k, v in m["law_at_point"].items()))
    design = report["design"]
    if design["minimum_pair_cover"]:
        print("Для различимых пар", ", ".join(design["minimum_pair_cover"]))
    if design["unseparated_pairs"]:
        print("Неразделённых пар", len(design["unseparated_pairs"]))
    if design["independent_probes"]:
        print("Для максимального ранга", ", ".join(design["independent_probes"]))
    print("Неограниченных направлений после всех проб", design["remaining_unbounded_dimensions"])
    if "minimax" in report:
        plan = report["minimax"]
        print("Целевой коэффициент", plan["target"])
        if not plan["best_finite"]:
            print("Ни одна отдельная проба не ограничивает коэффициент")
        for name in plan["best_finite"]:
            print("Минимальная ширина в худшем случае", name, plan["probes"][name]["worst_width"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas synth",
        description="Синтез моделей, точные границы и выбор следующего измерения",
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "model", nargs="?", type=Path, help="Библиотека моделей и наблюдения в TOML"
    )
    source.add_argument("--replay", type=Path, metavar="FILE.json", help="Пересчитать весь отчёт")
    parser.add_argument(
        "--observe",
        action="append",
        default=[],
        metavar="NAME=VALUE",
        help="Добавить результат явной пробы с её погрешностью",
    )
    parser.add_argument("--json", type=Path, metavar="FILE.json", help="Записать символьный отчёт")
    parser.add_argument(
        "--emit",
        type=Path,
        metavar="FILE.lean",
        help="Записать доказательство для матрицы неравенств",
    )
    parser.add_argument(
        "--verify", action="store_true", help="Проверить границы полной модели в Lean"
    )
    parser.add_argument(
        "--export",
        type=Path,
        metavar="FILE.toml",
        help="Передать однозначно определённый поток в lab",
    )
    parser.add_argument(
        "--candidate", type=int, help="Для экспорта выбрать минимальную модель по номеру с единицы"
    )
    parser.add_argument(
        "--degree", type=int, choices=range(9), help="Степень поиска в экспортируемом потоке"
    )
    parser.add_argument(
        "--extra", action="append", default=[], help="Дополнительная функция базиса для lab"
    )
    parser.add_argument(
        "--action-degree",
        type=int,
        choices=range(9),
        help="Включить поиск лагранжиана заданной степени при экспорте",
    )
    parser.add_argument(
        "--action-extra",
        action="append",
        default=[],
        help="Дополнить вариационный базис при экспорте",
    )
    args = parser.parse_args(argv)
    if args.replay and (args.observe or args.json):
        parser.error("При повторе нельзя менять данные или переписывать отчёт")
    if not args.export and (
        args.candidate is not None
        or args.degree is not None
        or args.extra
        or args.action_degree is not None
        or args.action_extra
    ):
        parser.error("Укажите --export")
    for path, suffix in [(args.json, ".json"), (args.emit, ".lean"), (args.export, ".toml")]:
        if path and (
            path.suffix != suffix or path.resolve() == (args.model or args.replay).resolve()
        ):
            parser.error(f"Укажите отдельный выходной файл {suffix}")
    try:
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            data = tomllib.loads(args.model.read_text(encoding="utf-8"))
            run = synthesize(observe(data, args.observe))
        display(run.report)
        if args.json:
            lab.write_file(args.json, lab.encode(run.report))
        if args.verify or args.emit:
            proof = generate(run)
            if args.verify:
                axioms = verify(proof, theorem=THEOREM)
                print("LEAN_VERIFIED · Матрица неравенств ·", ", ".join(axioms))
            if args.emit:
                lab.write_file(args.emit, proof)
        if args.export:
            lab.write_file(
                args.export,
                export_model(
                    run.report,
                    args.candidate,
                    args.degree or 0,
                    args.extra,
                    action_degree=args.action_degree,
                    action_extra=args.action_extra,
                ),
            )
        if args.replay:
            return 0
        return {"COMPATIBLE": 0, "INCONSISTENT": 2, "UNRESOLVED": 3}[run.report["status"]]
    except (OSError, ValueError, TypeError, RuntimeError, ArithmeticError) as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1
