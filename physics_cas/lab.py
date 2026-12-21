"""Run reproducible forward and inverse model searches from a TOML specification."""

import argparse
import json
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

import sympy as sp

from .expressions import Expressions, symbols
from .geometry import Metric, StaticLift
from .identities import Flow, State, Unresolved, fit
from .lab_lean import generate
from .lean import verify

FORMAT = "physics-cas/lab/1"
COMMON = {"kind", "variables", "parameters", "radius", "degree", "extra", "conserve", "solve"}
TYPES = {
    "flow": {"rates", "nonzero"},
    "metric": {"matrix", "vacuum"},
    "lift": {"gravity", "electric", "vector", "scale", "charge_mass", "vacuum"},
}


def strings(items):
    return [str(s) for s in items]


def components(matrix, coords):
    """Only nonzero components of the upper triangle of a symmetric tensor."""
    return (
        (coords[i], coords[j], matrix[i, j])
        for i in range(len(coords))
        for j in range(i, len(coords))
        if matrix[i, j] != 0
    )


def tensor(matrix, coords):
    return [{"i": str(i), "j": str(j), "value": str(v)} for i, j, v in components(matrix, coords)]


def model(data, substitutions):
    kind = data.get("kind")
    if not isinstance(kind, str) or kind not in TYPES:
        raise ValueError("kind должен быть flow, metric или lift")
    unknown = set(data) - COMMON - TYPES[kind]
    if unknown:
        raise ValueError("Неизвестные ключи модели " + ", ".join(sorted(unknown)))
    coords = symbols(data.get("variables"))
    params = symbols(data.get("parameters", []))
    radius = symbols(data.get("radius", []))
    if not coords or not set(radius) <= set(coords):
        raise ValueError("Укажите переменные и корректные координаты радиуса")
    env = Expressions(coords + params, radius)
    n = len(coords)
    variables = coords
    metric = projection = None
    if kind == "flow":
        for guard in env.vector(data.get("nonzero", [])):
            env.require_nonzero(guard)
        rates = tuple(e.xreplace(substitutions) for e in env.vector(data.get("rates"), n))
    else:
        velocity = tuple(sp.Symbol("v" + str(q)) for q in coords)
        if set(velocity) & set(coords + params):
            raise ValueError("Имена скоростей совпали с координатами или параметрами")
        variables = coords + velocity
        if kind == "metric":
            rows = data.get("matrix")
            if not isinstance(rows, list) or len(rows) != n:
                raise ValueError("Ожидалась квадратная матрица")
            matrix = sp.ImmutableMatrix([env.vector(row, n) for row in rows]).xreplace(
                substitutions
            )
            metric = Metric(coords, matrix)
            acceleration = metric.acceleration(velocity)
        else:

            def read(key):
                return env.parse(data.get(key)).xreplace(substitutions)

            potentials = [read(k) for k in ("gravity", "electric")]
            vector = [v.xreplace(substitutions) for v in env.vector(data.get("vector"), n)]
            scale, charge = read("scale"), read("charge_mass")
            if not (scale.free_symbols | charge.free_symbols) <= set(params):
                raise ValueError("scale и charge_mass должны быть постоянными параметрами")
            if any(str(p) in ("time", "null", "fiber") for p in params):
                raise ValueError("time, null и fiber зарезервированы для дополнительных координат")
            env.require_nonzero(scale)
            lifted = StaticLift(coords, *potentials, vector, scale)
            projection = lifted.reduce(velocity, charge)
            metric = lifted.metric
            acceleration = projection.acceleration
        env.require_nonzero(sp.factor(metric.matrix.det(method="domain-ge")))
        rates = velocity + acceleration
    state = State(variables, env.radius2)
    flow = Flow(state, rates)
    obs = Expressions(variables + params, radius)

    def functions(key):
        return tuple(e.xreplace(substitutions) for e in obs.vector(data.get(key, [])))

    required, extra = functions("conserve"), functions("extra")
    guards = {sp.factor(e.xreplace(substitutions)) for e in env.nonzero | obs.nonzero}
    for e in substitutions.values():
        guards.add(sp.factor(e.as_numer_denom()[1]))
    if any(g.has(sp.nan, sp.oo, -sp.oo, sp.zoo) or state.zero(g) for g in guards):
        raise ValueError("Особая подстановка вне области определения")
    guards = sorted({g.base if g.is_Pow else g for g in guards if g.free_symbols}, key=str)
    return flow, metric, projection, required, extra, guards


def constraints(flow, metric, conserved, vacuum):
    entries = [("d/dt " + str(e), flow.derivative(e)) for e in conserved]
    if vacuum:
        entries.extend(
            (f"Ric({i},{j})", value) for i, j, value in components(metric.ricci, metric.coordinates)
        )
    return entries


@dataclass(frozen=True)
class Experiment:
    report: dict
    flow: Flow | None = None
    integrals: tuple = ()
    guards: tuple = ()

    def certificate(self):
        if self.report["status"] != "SYMBOLIC" or not self.flow:
            raise ValueError("Модель не прошла проверку условий")
        return generate(self.flow, self.integrals, self.guards)


def experiment(data):
    """Keep the actual symbolic objects for proof generation. Never parse JSON formulas."""
    if not isinstance(data, dict):
        raise TypeError("Ожидалась модель в виде таблицы")
    metadata = {"format": FORMAT, "sympy": sp.__version__, "input": data}
    try:
        return _run(data, metadata)
    except Unresolved as exc:
        return Experiment({**metadata, "status": "UNRESOLVED", "reason": str(exc)})


def compute(data):
    return experiment(data).report


def _run(data, metadata):
    degree = data.get("degree", 0)
    if type(degree) is not int or not 0 <= degree <= 8:
        raise ValueError("Ожидалась целая степень от 0 до 8")
    vacuum = data.get("vacuum", False)
    if type(vacuum) is not bool:
        raise ValueError("vacuum должен быть логическим значением")
    unknowns = symbols(data.get("solve", []))
    params = symbols(data.get("parameters", []))
    if not set(unknowns) <= set(params):
        raise ValueError("solve содержит необъявленный параметр")
    result = {
        **metadata,
        "scope": "Exact identities on the regular domain at generic remaining parameters",
    }
    flow, metric, projection, conserved, extra, guards = model(data, {})
    if unknowns and not (vacuum or conserved):
        raise ValueError("Для solve нужны conserve или vacuum")
    if set(unknowns) & set().union(*(o.free_symbols for o in conserved)):
        raise ValueError("Задайте фиксированные наблюдаемые без искомых параметров")
    initial = constraints(flow, metric, conserved, vacuum)
    result["initial_residuals"] = {label: str(sp.factor(e)) for label, e in initial}
    result["initial_nonzero"] = strings(guards)
    if unknowns:
        solution = fit(flow.state, [e for _, e in initial], unknowns)
        result["fit"] = {
            "status": solution.status,
            "equations": solution.equations,
            "rank": solution.rank,
            "free": strings(solution.free),
            "parameters": {str(k): str(v) for k, v in solution.substitutions.items()},
        }
        if solution.status == "INCONSISTENT_GENERIC":
            result["status"] = solution.status
            return Experiment(result)
        flow, metric, projection, conserved, extra, guards = model(data, solution.substitutions)
    final = constraints(flow, metric, conserved, vacuum)
    remaining = {label: str(sp.factor(e)) for label, e in final if not flow.state.zero(e)}
    if remaining and unknowns:
        raise ArithmeticError("Условие нарушено после повторного построения модели")
    result["remaining_residuals"] = remaining
    result["nonzero"] = strings(guards)
    result["rates"] = {
        str(q): str(flow.state.compact(e)) for q, e in zip(flow.state.variables, flow.rates)
    }
    if metric:
        coords = metric.coordinates
        result["geometry"] = {
            "coordinates": strings(coords),
            "metric": tensor(metric.matrix, coords),
            "determinant": str(sp.factor(metric.matrix.det(method="domain-ge"))),
            "cyclic": strings(q for q in coords if not metric.matrix.has(q)),
            "ricci": tensor(metric.ricci, coords),
            "ricci_flat_identity": metric.ricci.is_zero_matrix is True,
            "scalar_curvature": str(sp.factor(sp.trace(metric.inverse * metric.ricci))),
        }
    if projection:
        result["geometry"]["fiber_speed"] = str(projection.fiber_speed)
        result["geometry"]["null_speed"] = str(projection.null_speed)
    integrals = ()
    if degree or extra:
        basis = flow.discover(degree, extra)
        integrals = basis.invariants
        result["search"] = {
            "basis_size": basis.size,
            "invariants": strings(flow.state.compact(e) for e in basis.invariants),
            "independent": list(basis.independent),
            "functional_rank": len(basis.independent),
        }
    result["status"] = "FAILED_IDENTITIES" if remaining else "SYMBOLIC"
    return Experiment(result, flow, integrals, tuple(guards))


def encode(report):
    return json.dumps(report, ensure_ascii=False, sort_keys=True, allow_nan=False, indent=2) + "\n"


def replay(path):
    recorded = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(recorded, dict) or recorded.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    regenerated = experiment(recorded.get("input"))
    if encode(regenerated.report) != encode(recorded):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return regenerated


def write_file(path, contents):
    path.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        staging = Path(temp) / path.name
        staging.write_text(contents, encoding="utf-8")
        staging.replace(path)


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas lab", description="Исследование потоков и метрик, подбор параметров"
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("model", nargs="?", type=Path, help="Спецификация эксперимента TOML")
    source.add_argument(
        "--replay", type=Path, metavar="FILE.json", help="Пересчитать отчёт и сравнить все поля"
    )
    parser.add_argument(
        "--verify", action="store_true", help="Проверить в Lean сохранение найденного базиса"
    )
    parser.add_argument(
        "--emit",
        type=Path,
        metavar="FILE.lean",
        help="Записать доказательство для итоговых уравнений",
    )
    parser.add_argument("--json", type=Path, metavar="FILE.json", help="Полный отчёт")
    args = parser.parse_args(argv)
    if args.json and (args.json.suffix != ".json" or args.replay):
        parser.error("--json ожидает путь .json и входной файл TOML")
    if args.emit and args.emit.suffix != ".lean":
        parser.error("--emit ожидает путь .lean")
    source_path = args.replay or args.model
    if any(path and path.resolve() == source_path.resolve() for path in (args.emit, args.json)):
        parser.error("Нельзя перезаписывать входной файл")
    try:
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            run = experiment(tomllib.loads(args.model.read_text(encoding="utf-8")))
        report = run.report
        print(report["status"], report.get("reason", ""))
        if "fit" in report:
            print("Поиск параметров", report["fit"]["status"])
            for p, value in report["fit"]["parameters"].items():
                print(f"{p} = {value}")
            if report["fit"]["free"]:
                print("Свободны", ", ".join(report["fit"]["free"]))
        for name, value in report.get("remaining_residuals", {}).items():
            print(name, "=", value)
        if "geometry" in report:
            geo = report["geometry"]
            print(
                "det g =",
                geo["determinant"],
                "· Ненулевых компонент Ricci над диагональю и на ней",
                len(geo["ricci"]),
            )
        for name, rate in report.get("rates", {}).items():
            print(f"d({name})/dt = {rate}")
        if "search" in report:
            print("Функциональный ранг", report["search"]["functional_rank"])
            for i, expr in enumerate(report["search"]["invariants"], 1):
                print(f"I{i} = {expr}")
        if args.json:
            write_file(args.json, encode(report))
        if args.emit or args.verify:
            proof = run.certificate()
            if args.verify:
                axioms = verify(proof)
                print(
                    "LEAN_VERIFIED · Сохранение базиса для итоговых уравнений ·", ", ".join(axioms)
                )
            if args.emit:
                write_file(args.emit, proof)
        if args.replay:
            return 0
        return {"SYMBOLIC": 0, "UNRESOLVED": 3}.get(report["status"], 2)
    except (
        ValueError,
        TypeError,
        ArithmeticError,
        OSError,
        RuntimeError,
        sp.PolynomialError,
    ) as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1
