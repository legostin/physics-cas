"""Field laboratory. Gauge identities, inverse actions and local conservation laws."""

import argparse
import json
import re
import sys
import tomllib
from collections import deque
from dataclasses import dataclass, replace
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

import sympy as sp

from .expressions import Expressions, symbols
from .identities import State, Unresolved, fit, monomials
from .jets import Balance, Jets, RankWitness, current_space, split
from .lab import encode, strings, write_file

FORMAT = "physics-cas/field/1"
KEYS = {
    "axes",
    "fields",
    "parameters",
    "solve",
    "fixed",
    "let",
    "lagrangian",
    "gauge",
    "current",
    "degree",
    "translations",
    "scan_zero",
}


@dataclass(frozen=True)
class Experiment:
    report: dict
    jets: Jets | None = None
    equations: tuple = ()
    gauges: tuple = ()
    balances: tuple = ()
    witness: RankWitness | None = None
    cases: tuple = ()

    def certificate(self):
        from .field_lean import generate

        if self.report["status"] != "SYMBOLIC" or not (self.balances or self.gauges):
            raise ValueError("Нет доказуемых тождеств")
        return generate(self)


def table(obj):
    if not isinstance(obj, dict):
        raise TypeError("Ожидалась таблица")
    return obj


def tables(obj):
    if not isinstance(obj, list):
        raise TypeError("Ожидался список таблиц")
    return list(map(table, obj))


def compile_input(data):
    if set(data) - KEYS:
        raise ValueError("Неизвестные поля модели " + ", ".join(sorted(set(data) - KEYS)))
    axes = symbols(data.get("axes"))
    fields = symbols(data.get("fields"))
    params = symbols(data.get("parameters", []))
    unknowns = symbols(data.get("solve", []))
    fixed = table(data.get("fixed", {}))
    constants = symbols(list(fixed))
    if not (set(unknowns) | set(constants)) <= set(params) or set(unknowns) & set(constants):
        raise ValueError("Проверьте объявления solve, fixed и parameters")
    jets = Jets(axes, fields)
    aliases = table(data.get("let", {}))
    names = symbols(list(aliases))
    all_names = (*axes, *jets.variables, *params, *names)
    if len(set(all_names)) != len(all_names):
        raise ValueError(
            "Имена полей, производных, координат, сокращений и параметров должны различаться"
        )
    env = Expressions(fields + jets.level[1] + params)
    for c, value in fixed.items():
        env.scope[c] = Expressions(()).parse(value)
    # JSON reports sort dictionary keys. Resolve named expressions by dependency.
    if any(not isinstance(value, str) for value in aliases.values()):
        raise ValueError("Сокращение должно быть выражением")
    dependencies = {
        name: set(re.findall(r"[a-zA-Z][a-zA-Z0-9_]*", value)) & aliases.keys()
        for name, value in aliases.items()
    }
    try:
        for name in TopologicalSorter(dependencies).static_order():
            env.scope[name] = env.parse(aliases[name])
    except CycleError as exc:
        raise ValueError("Циклическая ссылка в let") from exc
    density = env.parse(data.get("lagrangian"))
    d = len(axes)
    gauges = []
    for g in tables(data.get("gauge", [])):
        if set(g) - set(map(str, fields)):
            raise ValueError("Неизвестная компонента в gauge")
        rows = tuple(env.vector(g.get(str(f), ["0"] * (d + 1)), d + 1) for f in fields)
        if not any(e for row in rows for e in row):
            raise ValueError("Пустой генератор")
        if any(e.free_symbols & set(unknowns) for row in rows for e in row):
            raise ValueError("Задайте калибровочное преобразование независимо от solve")
        gauges.append(rows)
    if unknowns and not gauges:
        raise ValueError("Для подбора коэффициентов нужны калибровочные преобразования")
    labels, columns = [], []
    degree = data.get("degree", 0)
    for term in monomials(fields + jets.level[1], degree):
        for i, axis in enumerate(axes):
            labels.append(f"{axis} [{term}]")
            columns.append((tuple(term if i == j else sp.S.Zero for j in range(d)),))
    for item in tables(data.get("current", [])):
        if set(item) != {"name", "rows"}:
            raise ValueError("Каждый ток требует name и rows")
        symbols([item["name"]])
        rows = item["rows"]
        if not isinstance(rows, list) or not 1 <= len(rows) <= 16:
            raise ValueError("Нужны строки тока")
        labels.append(item["name"])
        columns.append(tuple(env.vector(row, d) for row in rows))
    if len(set(labels)) != len(labels) or len({len(col) for col in columns}) > 1:
        raise ValueError("Для токов нужны разные имена и общее число строк")
    if len(labels) > 1000:
        raise Unresolved("Более 1000 столбцов в поиске токов")
    if env.nonzero:
        raise ValueError("Поддерживаются только полиномы с числовыми знаменателями")
    for key in ("translations", "scan_zero"):
        if type(data.get(key, False)) is not bool:
            raise ValueError(f"{key} должен быть логическим значением")
    return jets, density, gauges, unknowns, labels, columns


def _run(data, report):
    jets, L, generators, unknowns, labels, columns = compile_input(data)
    equations = jets.euler(L)
    gauges = tuple(jets.gauge(equations, g) for g in generators)
    defects = [sp.expand(s - jets.div(row)) for s, row in gauges]
    report["initial_defects"] = strings(defects)
    if unknowns:
        coeffs = [c for e in defects for c in split(jets, e).values()]
        solution = fit(State(jets.fields), coeffs, unknowns)
        report["fit"] = {
            "status": solution.status,
            "rank": solution.rank,
            "free": strings(solution.free),
            "parameters": {str(k): str(v) for k, v in solution.substitutions.items()},
        }
        if solution.status == "INCONSISTENT_GENERIC":
            report["status"] = solution.status
            return Experiment(report)
        sub = solution.substitutions
        L = L.xreplace(sub)
        columns = [tuple(tuple(e.xreplace(sub) for e in row) for row in col) for col in columns]
        if any(e.as_numer_denom()[1].free_symbols for e in sub.values()):
            raise Unresolved("После подбора появился параметр в знаменателе")
        equations = jets.euler(L)
        gauges = tuple(jets.gauge(equations, g) for g in generators)
        defects = [sp.expand(s - jets.div(row)) for s, row in gauges]
        if any(defects):
            raise ArithmeticError("Нарушено калибровочное тождество после подстановки")
    report.update(
        lagrangian=str(L),
        equations=dict(zip(strings(jets.fields), strings(equations))),
        defects=strings(defects),
    )
    if any(defects):
        report["status"] = "FAILED_IDENTITIES"
        return Experiment(report)
    balances = []
    witness = None
    if data.get("translations"):
        currents = jets.translations(L)
        qs = tuple(tuple(-jets.shift[f, i] for f in jets.fields) for i in range(len(jets.axes)))
        for i, row in enumerate(currents):
            if sp.expand(jets.div(row) - sum(v * e for v, e in zip(qs[i], equations))) != 0:
                raise ArithmeticError("Нарушено тождество переносов")
        report["translations"] = [strings(row) for row in currents]
        balances.append(Balance((), currents, qs))
    if columns:
        shell, M, null, found, witness = current_space(jets, equations, columns)
        report["search"] = {
            "columns": labels,
            "rows_per_current": len(columns[0]),
            "coefficient_rows": M.rows,
            "pivots": strings(shell.pivots),
            "minor": str(shell.determinant),
            "minor_factors": [str(f) for f, _ in sp.factor_list(shell.determinant)[1]],
            "rank": M.to_DM().rank(),
            "identically_divergence_free": [strings(w) for w in null],
            "basis": [
                {
                    "weights": strings(b.weights),
                    "currents": [strings(row) for row in b.currents],
                    "multipliers": [strings(row) for row in b.multipliers],
                }
                for b in found
            ],
        }
        balances.extend(found)
        if witness:
            report["search"]["witness"] = witness.report()
        if not found:
            report["status"] = "NO_CURRENT"
            return Experiment(report, jets, equations, gauges, tuple(balances), witness)
    report["status"] = "SYMBOLIC"
    return Experiment(report, jets, equations, gauges, tuple(balances), witness)


def _scan(run):
    """Follow parameter factors of the rank witnesses, including intersections."""
    data = run.report["input"]
    if "search" not in run.report:
        raise ValueError("Для scan_zero нужен поиск локальных токов")
    parameters = (
        set(data.get("parameters", [])) - set(data.get("solve", [])) - set(data.get("fixed", {}))
    )
    queue = deque([((), run)])
    seen = {()}
    cases, records, unresolved = [], [], []
    while queue:
        zeros, case = queue.popleft()
        s = case.report.get("search")
        if not s or (s["rank"] and not case.witness):
            unresolved.append({"zero": list(zeros), "reason": "No rank witness"})
            continue
        exceptional = set(s["minor_factors"]) | set(
            s.get("witness", {}).get("exceptional_factors", [])
        )
        for factor in sorted(exceptional):
            if factor not in parameters:
                unresolved.append({"zero": list(zeros), "factor": factor})
                continue
            key = tuple(sorted(set(zeros) | {factor}))
            if key in seen:
                continue
            if len(seen) >= 32:
                raise Unresolved("Более 32 случаев при разбиении")
            seen.add(key)
            spec = {k: v for k, v in data.items() if k != "scan_zero"}
            spec["fixed"] = {**data.get("fixed", {}), **dict.fromkeys(key, "0")}
            try:
                child = experiment(spec)
            except ValueError as exc:
                unresolved.append({"zero": list(key), "reason": str(exc)})
                continue
            cases.append(child)
            records.append({"zero": list(key), "result": child.report})
            queue.append((key, child))
    run.report["scan"] = {"cases": records, "unresolved": unresolved}
    if unresolved:
        run.report["status"] = "UNRESOLVED"
    return replace(run, cases=tuple(cases))


def experiment(data):
    report = {
        "format": FORMAT,
        "input": table(data),
        "sympy": sp.__version__,
        "scope": "Polynomial local identities at generic parameters, commuting partial derivatives",
    }
    try:
        run = _run(data, report)
        if data.get("scan_zero") and report["status"] in ("SYMBOLIC", "NO_CURRENT"):
            return _scan(run)
        return run
    except Unresolved as exc:
        return Experiment({**report, "status": "UNRESOLVED", "reason": str(exc)})


def replay(path):
    saved = table(json.loads(path.read_text(encoding="utf-8")))
    if saved.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    run = experiment(saved.get("input"))
    if encode(run.report) != encode(saved):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return run


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas field",
        description="Полевые уравнения, калибровочные тождества и локальные токи",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("model", nargs="?", type=Path)
    src.add_argument("--replay", type=Path, metavar="FILE.json")
    parser.add_argument("--json", type=Path, metavar="FILE.json")
    parser.add_argument("--emit", type=Path, metavar="FILE.lean")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--case", type=int, help="Показать и проверить случай scan_zero с единицы")
    args = parser.parse_args(argv)
    if args.replay and args.json:
        parser.error("Укажите один источник отчёта")
    for p, suffix in ((args.json, ".json"), (args.emit, ".lean")):
        if p and (p.suffix != suffix or p.resolve() == (args.model or args.replay).resolve()):
            parser.error("Проверьте путь выходного файла " + suffix)
    try:
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            run = experiment(tomllib.loads(args.model.read_text(encoding="utf-8")))
        if args.case is not None:
            if args.json or not 1 <= args.case <= len(run.cases):
                raise ValueError("Выберите существующий случай без --json")
            run = run.cases[args.case - 1]
            print("Подстановка", run.report["input"]["fixed"])
        r = run.report
        print(r["status"], r.get("reason", ""))
        for name, value in r.get("fit", {}).get("parameters", {}).items():
            print(name, "=", value)
        for name, value in r.get("equations", {}).items():
            print(f"E[{name}] =", value)
        for i, value in enumerate(r.get("defects", []), 1):
            print("Остаток калибровочного тождества", i, "=", value)
        if "search" in r:
            s = r["search"]
            print(
                "Токов",
                len(s["basis"]),
                "· Нулевых дивергенций без уравнений",
                len(s["identically_divergence_free"]),
            )
            for row in s["basis"]:
                print(
                    " + ".join(
                        f"({c}) {name}" for name, c in zip(s["columns"], row["weights"]) if c != "0"
                    )
                )
        for i, item in enumerate(r.get("scan", {}).get("cases", []), 1):
            detail = item["result"]
            print(
                "Случай",
                i,
                "= 0 для",
                ", ".join(item["zero"]),
                detail["status"],
                "· Токов",
                len(detail.get("search", {}).get("basis", [])),
            )
        for item in r.get("scan", {}).get("unresolved", []):
            print("Не разобрано", item)
        if args.json:
            write_file(args.json, encode(r))
        if args.emit or args.verify:
            source = run.certificate()
            if args.verify:
                from .field_lean import THEOREM
                from .lean import verify

                print(
                    "LEAN_VERIFIED · Локальные тождества на производных ·",
                    ", ".join(verify(source, theorem=THEOREM)),
                )
            if args.emit:
                write_file(args.emit, source)
        if args.replay:
            return 0
        return {"SYMBOLIC": 0, "UNRESOLVED": 3}.get(r["status"], 2)
    except (
        ValueError,
        TypeError,
        OSError,
        ArithmeticError,
        RuntimeError,
        sp.PolynomialError,
    ) as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1
