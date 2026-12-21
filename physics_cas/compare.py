"""Compare on-shell families by accessible local observations and their errors."""

import argparse
import json
import sys
import tomllib
from dataclasses import dataclass, field
from itertools import combinations
from pathlib import Path

import sympy as sp

from . import observations as obs
from . import windows
from .expressions import Expressions, symbols
from .lab import encode, write_file

FORMAT = "physics-cas/compare/1"


def load(path):
    """Resolve TOML references once. Replays read only the embedded inputs."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    models = data.get("models")
    if not isinstance(models, dict) or not all(
        isinstance(s, str) and s.endswith(".toml") for s in models.values()
    ):
        raise ValueError("В models нужны пути к TOML моделей curved")
    data["models"] = {
        name: tomllib.loads((path.parent / src).read_text(encoding="utf-8"))
        for name, src in models.items()
    }
    return data


def records(items, required):
    if not isinstance(items, list) or not items:
        raise ValueError("Нужен непустой список вариантов или условий")
    for row in items:
        if not isinstance(row, dict) or set(row) != required:
            raise ValueError("Ожидались поля " + ", ".join(sorted(required)))
    symbols([row["name"] for row in items])
    return {row["name"]: row for row in items}


def constants(values):
    if not isinstance(values, dict):
        raise TypeError("Ожидалась таблица постоянных")
    env = Expressions(())
    return {s: env.parse(values[str(s)]) for s in symbols(list(values))}


@dataclass(frozen=True)
class Comparison:
    report: dict
    axis: object
    plan: tuple
    profiles: dict = field(default_factory=dict, repr=False, compare=False)

    def certificate(self):
        from . import compare_lean

        return compare_lean.generate(self)


def experiment(data):
    keys = {
        "axis",
        "observer",
        "at",
        "interval",
        "positive",
        "models",
        "candidate",
        "setting",
        "probes",
        "infer",
    }
    if not isinstance(data, dict) or set(data) - keys:
        raise ValueError("Проверьте поля сравнения")
    axis = symbols([data.get("axis")])[0]
    observer = symbols([data.get("observer")])[0]
    at = constants(data.get("at"))
    interval = Expressions(()).vector(data.get("interval"), 2)
    if interval[0] >= interval[1]:
        raise ValueError("Нужен возрастающий интервал")
    positive = set(map(str, symbols(data.get("positive", []))))
    errors = dict(sorted((str(k), v) for k, v in constants(data.get("probes")).items()))
    if not errors or set(errors) - obs.PROBES or any(v < 0 for v in errors.values()):
        raise ValueError("Укажите известные каналы и неотрицательные погрешности")
    if positive - obs.POSITIVE:
        raise ValueError("Неизвестное условие положительности")
    models = data.get("models")
    if (
        not isinstance(models, dict)
        or not models
        or any(not isinstance(src, dict) for src in models.values())
    ):
        raise ValueError("Ожидались вложенные спецификации моделей")
    symbols(list(models))
    templates = {key: obs.compile_model(src) for key, src in models.items()}
    for template in templates.values():
        axes = template.system.axes
        if (
            axes != next(iter(templates.values())).system.axes
            or axis not in axes
            or observer not in axes
            or set(at) != set(axes) - {axis}
        ):
            raise ValueError("Нужны общая карта, наблюдатель и остальные координаты в at")
    candidates = records(data.get("candidate"), {"name", "model", "parameters"})
    settings = records(data.get("setting"), {"name", "parameters"})
    if len(candidates) < 2:
        raise ValueError("Нужны хотя бы две модели для сравнения")
    for c in candidates.values():
        if not isinstance(c["model"], str) or c["model"] not in templates:
            raise ValueError("Неизвестная модель")
    infer = symbols(data.get("infer", []))
    if infer and len({c["model"] for c in candidates.values()}) != 1:
        raise ValueError("Для infer нужен единый шаблон")

    options, scenes, symbolic, profiles_by_setting = [], {}, {}, {}
    identical = set(combinations(candidates, 2))
    for label, setting in settings.items():
        shared = constants(setting["parameters"])
        profiles = {}
        variables = None
        for name, case in candidates.items():
            template = templates[case["model"]]
            own = constants(case["parameters"])
            if set(own) & set(shared):
                raise ValueError("Параметры кандидата и фона пересекаются")
            if infer:
                if set(infer) != set(own):
                    raise ValueError("В infer нужны все параметры кандидата")
                variables = shared | {k: k for k in infer}
            profiles[name] = obs.profile(template, shared | own, observer, at, errors, positive)
        found, cells = windows.arrangement(label, profiles, axis, interval, errors)
        options.extend(found)
        scenes[label] = {
            "common_chart_groups": obs.equalities(profiles),
            "profiles": {
                name: {k: str(sp.factor(v)) for k, v in p.signals.items()}
                for name, p in profiles.items()
            },
            **cells,
        }
        if cells["accessible_cells"]:
            identical = {
                (a, b)
                for a, b in identical
                if all(
                    sp.cancel(profiles[a].signals[key] - profiles[b].signals[key]) == 0
                    for key in errors
                )
            }
            if infer:
                symbolic[label] = obs.profile(template, variables, observer, at, errors, positive)
            scenes[label]["residual_orders"] = [
                {
                    "pair": [a, b],
                    "orders": obs.first_difference(profiles[a].system, profiles[b].system, at),
                }
                for a, b in combinations(profiles, 2)
            ]
        profiles_by_setting[label] = profiles

    covered, chosen = windows.minimum_cover(options)
    plan = tuple(
        windows.window(c, profiles_by_setting[c.setting], axis, interval, errors[c.probe])
        for c in chosen
    )
    missing = [list(p) for p in combinations(candidates, 2) if p not in covered]
    accessible = any(scene["accessible_cells"] for scene in scenes.values())
    order = list(combinations(candidates, 2))
    report = {
        "format": FORMAT,
        "input": data,
        "sympy": sp.__version__,
        "scope": "Local profiles on a common chart. Independent bounded errors. Minimum number of single-channel readings separating every separable pair.",
        "backgrounds": {k: v.background for k, v in templates.items()},
        "settings": scenes,
        "status": (
            "NO_DOMAIN"
            if not accessible
            else "SEPARATED"
            if not missing
            else "PARTIAL"
            if covered
            else "INDISTINGUISHABLE"
        ),
        "identical_profiles": [list(p) for p in order if p in identical] if accessible else [],
        "unseparated": missing,
        "minimum_readings": len(plan),
        "plan": [w.as_dict() for w in plan],
    }
    if infer:
        report["identification"] = obs.directions(symbolic, infer, axis)
    return Comparison(report, axis, plan, profiles_by_setting)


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
        prog="physics_cas compare",
        description="Сравнить решения curved и подобрать измерения с ограниченной погрешностью",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("spec", nargs="?", type=Path)
    src.add_argument("--replay", type=Path, metavar="FILE.json")
    parser.add_argument("--json", type=Path, metavar="FILE.json")
    parser.add_argument("--emit", type=Path, metavar="FILE.lean")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument(
        "--error",
        action="append",
        default=[],
        metavar="PROBE=NUMBER",
        help="Изменить абсолютную погрешность канала",
    )
    args = parser.parse_args(argv)
    if args.replay and (args.json or args.error):
        parser.error("В режиме воспроизведения отчёт не изменяется")
    for dest, suffix in ((args.json, ".json"), (args.emit, ".lean")):
        if dest and (
            dest.suffix != suffix or dest.resolve() == (args.spec or args.replay).resolve()
        ):
            parser.error("Проверьте выходной файл " + suffix)
    try:
        if args.replay:
            run = replay(args.replay)
        else:
            data = load(args.spec)
            changed = set()
            for item in args.error:
                key, sep, value = item.partition("=")
                if (
                    not sep
                    or key in changed
                    or not isinstance(data.get("probes"), dict)
                    or key not in data["probes"]
                ):
                    raise ValueError("Укажите известный канал один раз в форме имя=число")
                changed.add(key)
                data["probes"][key] = value
            run = experiment(data)
        r = run.report
        if args.replay:
            print("REPRODUCED")
        print(r["status"], "· измерений для различимых пар", len(run.plan))
        for w in run.plan:
            print(w.choice.setting, w.choice.probe, "на", w.interval, "· пар", len(w.choice.pairs))
        if r["unseparated"]:
            print("Не разделены", r["unseparated"])
        if "identification" in r:
            ident = r["identification"]
            print("Ранг", ident["rank"], "из", len(ident["parameters"]))
            print("Порядок", ident["parameters"], "· ядро", ident["nullspace"])
        if args.json:
            write_file(args.json, encode(r))
        if args.emit or args.verify:
            source = run.certificate()
            if args.verify:
                from .compare_lean import THEOREM
                from .lean import verify

                print(
                    "LEAN_VERIFIED · Границы показаний ·",
                    ", ".join(verify(source, theorem=THEOREM)),
                )
            if args.emit:
                write_file(args.emit, source)
        return 0 if args.replay or r["status"] == "SEPARATED" else 2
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
