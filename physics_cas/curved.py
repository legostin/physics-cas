"""Exact inverse problems on curved charts."""

import argparse
import json
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

import sympy as sp

from . import curved_lean, locus, slices
from .curvature import Coupled, phi
from .expressions import Expressions, symbols
from .geometry import Metric
from .identities import Unresolved
from .lab import encode, write_file

FORMAT = "physics-cas/curved/1"


@dataclass(frozen=True)
class Model:
    system: Coupled
    params: tuple
    unknowns: tuple
    guards: tuple


def model(data):
    keys = {
        "coordinates",
        "parameters",
        "metric",
        "vector",
        "scalar",
        "theory",
        "solve",
        "nonzero",
        "fixed",
        "slice",
    }
    if not isinstance(data, dict) or set(data) - keys:
        raise ValueError("Проверьте поля спецификации")
    xs = symbols(data.get("coordinates"))
    params = symbols(data.get("parameters", []))
    solve = symbols(data.get("solve", []))
    n = len(xs)
    if not 2 <= n <= 5 or phi in (*xs, *params) or not set(solve) <= set(params):
        raise ValueError("Нужны 2–5 координат и объявленные параметры, имя phi зарезервировано")
    env = Expressions(xs + params)
    fixed = data.get("fixed", {})
    if not isinstance(fixed, dict) or not set(symbols(list(fixed))) <= set(params) - set(solve):
        raise ValueError("В fixed допустимы только объявленные параметры вне solve")
    numbers = {k: Expressions(()).parse(v) for k, v in fixed.items()}
    env.scope.update(numbers)
    rows = data.get("metric")
    if not isinstance(rows, list) or len(rows) != n:
        raise ValueError("Нужна квадратная матрица метрики")
    metric = Metric(xs, [env.vector(row, n) for row in rows])
    env.require_nonzero(metric.matrix.det(method="domain-ge"))
    for g in env.vector(data.get("nonzero", [])):
        env.require_nonzero(g)
    vector = env.vector(data.get("vector", ["0"] * n), n)
    scalar = env.parse(data.get("scalar", "0"))
    theory = data.get("theory", {})
    defaults = {"curvature": "1", "kinetic": "1", "gauge": "1", "energy": "0"}
    if not isinstance(theory, dict) or set(theory) - defaults.keys():
        raise ValueError("Неизвестные члены действия")
    functions = Expressions((*params, phi))
    functions.scope.update(numbers)
    terms = {k: functions.parse(theory.get(k, v)) for k, v in defaults.items()}
    for g in functions.nonzero:
        env.require_nonzero(g.xreplace({phi: scalar}))
    system = Coupled(metric, vector, scalar, **terms)
    guards = set()
    for g in env.nonzero:
        for p in g.as_numer_denom():
            if sp.expand(p) == 0:
                raise ValueError("Тождественно нулевой знаменатель")
            guards.update(f for f, _ in sp.factor_list(p)[1])
    return Model(
        system,
        tuple(p for p in params if str(p) not in fixed),
        solve,
        tuple(sorted(guards, key=str)),
    )


def specialize(system, substitutions):
    def s(e):
        return e.xreplace(substitutions)

    metric = Metric(system.axes, system.metric.matrix.xreplace(substitutions))
    return Coupled(
        metric,
        tuple(map(s, system.potential)),
        s(system.scalar),
        s(system.curvature),
        s(system.kinetic),
        s(system.gauge),
        s(system.energy),
    )


@dataclass(frozen=True)
class Experiment:
    report: dict
    system: Coupled | None = None
    solution: locus.Locus | None = None
    parts: tuple = ()

    def certificate(self):
        if self.report["status"] not in ("SYMBOLIC", "CONDITIONAL"):
            raise ValueError("Модель не прошла символьную проверку")
        return curved_lean.generate(self)


def experiment(data):
    report = {
        "format": FORMAT,
        "input": data,
        "sympy": sp.__version__,
        "scope": "Rational local field equations on the stated nonzero domain. No claim of real existence or global regularity.",
    }
    try:
        m = model(data)
        original = m.system
        raw = dict(original.equations())
        if any(original.identities):
            raise ArithmeticError("Не выполнены дифференциальные тождества исходной модели")
        rows = locus.obligations(raw, original.axes)
        report["initial"] = {
            "nonzero": list(map(str, m.guards)),
            "coefficient_counts": {name: len(row) for name, row in rows.items()},
            "differential_identities": list(map(str, original.identities)),
        }
        if m.unknowns:
            solution = locus.solve(rows, original.axes, m.unknowns, m.params, m.guards)
            report["fit"] = {
                "equations": solution.initial_count,
                "elimination_input": solution.reduced_count,
                "parameters": {
                    str(k): str(sp.factor(v)) for k, v in solution.substitutions.items()
                },
                "relations": list(map(str, solution.relations)),
                "remaining_symbols": list(map(str, solution.variables)),
            }
            if solution.inconsistent:
                return Experiment({**report, "status": "INCONSISTENT"})
        else:
            if rows:
                report["residuals"] = {k: str(v) for k, v in raw.items() if v != 0}
                return Experiment({**report, "status": "FAILED_IDENTITIES"})
            solution = locus.Locus({}, (), m.params, 0, 0)
        system = (
            specialize(original, solution.substitutions) if solution.substitutions else original
        )
        guards = set()
        for g in m.guards:
            expr = sp.factor(g.xreplace(solution.substitutions))
            if solution.divide(expr, system.axes)[1] == 0:
                raise ArithmeticError("Нет регулярной области после подстановки")
            guards.update(f for f, _ in sp.factor_list(expr)[1])
        if any(system.identities):
            raise ArithmeticError("Нарушены тождества после подстановки")
        components = tuple(curved_lean.components(system, solution))
        if "slice" in data:
            if not isinstance(data["slice"], list):
                raise TypeError("Укажите сечения через [[slice]]")
            report["slices"] = [slices.analyze(s, system, solution, guards) for s in data["slice"]]
        report.update(
            status="CONDITIONAL" if solution.relations else "SYMBOLIC",
            nonzero=sorted(map(str, guards)),
            metric=[[str(sp.factor(x)) for x in row] for row in system.metric.matrix.tolist()],
            determinant=str(sp.factor(system.metric.matrix.det(method="domain-ge"))),
            vector=list(map(str, system.potential)),
            scalar=str(system.scalar),
            theory={
                key: str(getattr(system, key))
                for key in ("curvature", "kinetic", "gauge", "energy")
            },
            ricci_scalar=str(sp.factor(system.ricci_scalar)),
            maxwell_square=str(sp.factor(system.F2)),
            differential_identities=list(map(str, system.identities)),
            checked_components=len(raw),
            certificates={
                c.label: {
                    "denominator": str(c.denominator),
                    "numerators": list(map(str, c.numerators)),
                    "multipliers": list(map(str, c.multipliers)),
                }
                for c in components
            },
        )
        return Experiment(report, system, solution, components)
    except Unresolved as exc:
        return Experiment({**report, "status": "UNRESOLVED", "reason": str(exc)})


def replay(path):
    saved = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(saved, dict) or saved.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    run = experiment(saved.get("input"))
    if encode(run.report) != encode(saved):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return run


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas curved",
        description="Совместные решения уравнений метрики, электромагнитного и скалярного полей",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("model", nargs="?", type=Path)
    src.add_argument("--replay", type=Path, metavar="FILE.json")
    parser.add_argument("--json", type=Path, metavar="FILE.json")
    parser.add_argument("--emit", type=Path, metavar="FILE.lean")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument(
        "--set",
        action="append",
        default=[],
        metavar="NAME=NUMBER",
        help="Зафиксировать числовое значение параметра до расчёта",
    )
    args = parser.parse_args(argv)
    if args.replay and (args.json or args.set):
        parser.error("При воспроизведении нельзя изменять вход или отчёт")
    for path, suffix in ((args.json, ".json"), (args.emit, ".lean")):
        if path and (
            path.suffix != suffix or path.resolve() == (args.model or args.replay).resolve()
        ):
            parser.error("Проверьте путь выходного файла " + suffix)
    try:
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            data = tomllib.loads(args.model.read_text(encoding="utf-8"))
            seen = set()
            for item in args.set:
                key, sep, value = item.partition("=")
                if not sep or key in seen or not isinstance(data.get("fixed", {}), dict):
                    raise ValueError("Укажите каждую подстановку один раз в виде имя=число")
                seen.add(key)
                data.setdefault("fixed", {})[key] = value
            run = experiment(data)
        r = run.report
        print(r["status"], r.get("reason", ""))
        for name, value in r.get("fit", {}).get("parameters", {}).items():
            print(name, "=", value)
        for eq in r.get("fit", {}).get("relations", []):
            print(eq, "= 0")
        for name, value in r.get("residuals", {}).items():
            print(name, "=", value)
        if "metric" in r:
            print("Ненулевые выражения", ", ".join(r["nonzero"]) or "—")
            print("R =", r["ricci_scalar"], "· F² =", r["maxwell_square"])
            print("Проверено компонент", r["checked_components"])
        for i, cut in enumerate(r.get("slices", []), 1):
            print("Сечение", i)
            for event in cut["events"]:
                print(
                    "  ",
                    event["interval"],
                    ", ".join(h["kind"] + " " + h["name"] for h in event["hits"]),
                )
        if args.json:
            write_file(args.json, encode(r))
        if args.emit or args.verify:
            source = run.certificate()
            if args.verify:
                from .lean import verify

                print(
                    "LEAN_VERIFIED · Полиномиальные равенства в заданной карте ·",
                    ", ".join(verify(source, theorem=curved_lean.THEOREM)),
                )
            if args.emit:
                write_file(args.emit, source)
        if args.replay:
            return 0
        return {"SYMBOLIC": 0, "CONDITIONAL": 0, "UNRESOLVED": 3}.get(r["status"], 2)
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
