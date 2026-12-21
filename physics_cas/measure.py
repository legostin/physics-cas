"""Plan finite, noisy measurements on validated solutions and condition on actual readouts."""

import argparse
import json
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

import sympy as sp

from . import validated
from .design import Probe, Span, design
from .expressions import symbols
from .lab import encode, write_file
from .measure_models import laboratory, number, radial

FORMAT = "physics-cas/measure/1"
SCOPE = (
    "Enclosures of rational ODE solutions, point probes with bounded additive errors, "
    "one fixed unknown additive offset per instrument. No probability law or repeated "
    "trials. Cost optimality only over the supplied finite menu."
)


def table(spec, size=24, required=True):
    if not isinstance(spec, dict) or len(spec) > size or (required and not spec):
        raise ValueError(f"Проверьте таблицу, допускается до {size} записей")
    symbols(list(spec))
    return sorted(spec.items())


def load(path):
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    if data.get("kind") == "radial" and isinstance(data.get("models"), str):
        source = json.loads((path.parent / data["models"]).read_text(encoding="utf-8"))
        if (
            not isinstance(source, dict)
            or set(source) != {"dimension", "models"}
            or source["dimension"] != data.get("dimension")
        ):
            raise ValueError("Проверьте формат и размерность библиотеки radial")
        data["models"] = source["models"]
    if data.get("kind") == "lab":
        for _, m in table(data.get("models")):
            if isinstance(m, dict) and isinstance(m.get("lab"), str):
                m["lab"] = tomllib.loads((path.parent / m["lab"]).read_text(encoding="utf-8"))
    return data


def instruments(data, scenes):
    biases = {"": Span(sp.S.Zero, sp.S.Zero)}
    for name, cap in table(data.get("bias", {}), required=False):
        limit = number(cap)
        if limit < 0:
            raise ValueError("Укажите неотрицательную границу сдвига")
        biases[name] = Span(-limit, limit)
    probes = {}
    for name, spec in table(data.get("probes"), 16):
        if (
            not isinstance(spec, dict)
            or set(spec) - {"at", "scene", "channel", "error", "cost", "instrument"}
            or not {"at", "scene", "channel", "error"} <= set(spec)
        ):
            raise ValueError("Для пробы нужны at, scene, channel, error")
        p = Probe(
            name,
            spec["scene"],
            spec["channel"],
            number(spec["at"]),
            number(spec["error"]),
            spec.get("instrument", ""),
            spec.get("cost", 1),
        )
        if not isinstance(p.scene, str) or p.scene not in scenes or not isinstance(p.channel, str):
            raise ValueError("Проверьте имя опыта и канала")
        if not isinstance(p.group, str) or p.group not in biases:
            raise ValueError("Неизвестная группа калибровки")
        if type(p.cost) is not int or p.cost < 1 or p.error < 0:
            raise ValueError("Стоимость должна быть целой положительной, ошибка неотрицательной")
        probes[name] = p
    seen = {k: number(v) for k, v in table(data.get("observed", {}), required=False)}
    if set(seen) - probes.keys():
        raise ValueError("Нет такой пробы среди предложенных")
    return biases, probes, seen


@dataclass(frozen=True)
class Run:
    report: dict
    predictions: dict
    probes: dict
    biases: dict
    observed: dict

    def certificate(self):
        from .measure_lean import generate

        return generate(self)


def forecast(setups, step, order, parameter=None):
    signals, paths = {}, {}
    for label, (system, at, initial, chosen) in setups.items():
        state = initial if parameter is None else (*initial, parameter)
        try:
            values, paths[label] = validated.integrate(
                system, at, state, [p.at for p in chosen], step=step, order=order
            )
        except validated.Unresolved as exc:
            raise validated.Unresolved(f"{label} · {exc}") from exc
        for p in chosen:
            signals[p.name] = Span(*values[p.at][p.channel].rational())
    return signals, paths


def experiment(data):
    keys = {"kind", "step", "order", "probes", "scenes", "models", "bias", "observed", "scan"}
    if not isinstance(data, dict) or data.get("kind") not in ("radial", "lab", "response"):
        raise ValueError("Нужен kind radial, lab или response")
    spherical = data["kind"] == "radial"
    static = data["kind"] == "response"
    if static and "families" not in data:
        raise ValueError("Для response нужен режим families")
    required = set() if static else {"dimension" if spherical else "outputs"}
    if set(data) - (keys | required | {"joint", "families"}) or not required <= data.keys():
        raise ValueError("Проверьте ключи опыта и поля модели")
    step = number(data.get("step", "1/40"))
    order = data.get("order", 10)
    scenes = dict(table(data.get("scenes")))
    models = table(data.get("models"))
    biases, probes, observed = instruments(data, scenes)
    if data["kind"] == "lab":
        table(data["outputs"])
    report = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "scope": SCOPE,
        "input": data,
        "order": order,
        "step": str(step),
        "fractional_bits": validated.BITS,
    }
    if "families" in data:
        from .families import solve

        if "joint" in data or "scan" in data:
            raise ValueError("Выберите один режим поиска")
        report["scope"] = (
            "Independent parameter fits for each family. Uniform bounded errors, one fixed "
            "offset per instrument within each fit. Separation is conditional on the affine "
            "covers. Cost and precision refer to the given future probe menu."
        )
        report.update(
            solve(data["families"], data, models, scenes, probes, biases, observed, step, order)
        )
        return Run(report, {}, probes, biases, observed)
    if "joint" in data:
        from .joint import solve

        if "scan" in data:
            raise ValueError("Выберите один режим scan или joint")
        report["scope"] = (
            "Joint affine enclosures with bounded errors. Projected intervals cannot "
            "be combined independently. Optional coefficients outside a support are "
            "zero. A compatible model need not be unique. No statistical coverage."
        )
        report.update(
            solve(data["joint"], data, models, scenes, probes, biases, observed, step, order)
        )
        return Run(report, {}, probes, biases, observed)
    if "scan" in data:
        from .scan import parse, scan

        config = parse(data["scan"])
        if len(models) != 1:
            raise ValueError("Для scan нужна одна параметрическая модель")
        parameter = config[0]
    else:
        parameter = None
    paths = {}
    predictions = {}
    for name, model in models:
        setups = {}
        for label, scene in scenes.items():
            chosen = [p for p in probes.values() if p.scene == label]
            if not chosen:
                continue
            if spherical:
                system, at, initial = radial(data["dimension"], model, scene, parameter)
            else:
                system, at, initial = laboratory(model, scene, data["outputs"], parameter)
            if any(p.channel not in system.outputs for p in chosen):
                raise ValueError("Неизвестный канал измерения")
            setups[label] = (system, at, initial, chosen)
        if parameter is not None:
            from functools import partial

            enclose = partial(forecast, setups, step, order)
            report.update(
                scan(config, lambda box, fn=enclose: fn(box)[0], probes, biases, observed)
            )
            return Run(report, {}, probes, biases, observed)
        try:
            predictions[name], paths[name] = forecast(setups, step, order)
        except validated.Unresolved as exc:
            report.update(status="UNRESOLVED", failure={"model": name, "reason": str(exc)})
            return Run(report, {}, probes, biases, observed)
    report["paths"] = paths
    report["predictions"] = {
        m: {k: r.report() for k, r in row.items()} for m, row in predictions.items()
    }
    report.update(design(predictions, probes, biases, observed))
    return Run(report, predictions, probes, biases, observed)


def replay(path):
    saved = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(saved, dict) or saved.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    run = experiment(saved.get("input"))
    if encode(saved) != encode(run.report):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return run


def with_readings(data, items):
    values = dict(table(data.get("observed", {}), required=False))
    for item in items:
        name, sep, value = item.partition("=")
        if not sep or name in values:
            raise ValueError("Нужно новое наблюдение в виде имя=значение")
        values[name] = value
    return data | {"observed": values}


def decimal(q, *, upper):
    """Readable outward rounding. Retain full fractions in the report and proofs."""
    scale = 10**14
    n = int((sp.ceiling if upper else sp.floor)(q * scale))
    whole, part = divmod(abs(n), scale)
    return f"{'-' if n < 0 else ''}{whole}.{part:014d}"


def summary(run, show):
    r = run.report
    print(r["status"])
    if "families" in r:
        from .families import summary as show_families

        show_families(r, show)
        return
    if "failure" in r:
        f = r["failure"]
        print(f["model"], f["reason"])
        return
    if "coordinates" in r:

        def approx(v, up=False):
            return decimal(sp.Rational(v), upper=up)

        for name, info in r["projections"].items():
            for label, kind in (("не исключены", "outer"), ("подтверждены", "inner")):
                print(
                    name,
                    "·",
                    label,
                    ", ".join(f"[{approx(a)}, {approx(b, True)}]" for a, b in info[kind]) or "нет",
                )
        if link := r["relation"]:
            print(
                "Ограниченная комбинация ·",
                link["coefficients"],
                "· доля исходной ширины ≤",
                approx(link["relative_width"], True),
            )
            print(
                "  Внешние границы ·",
                approx(link["outer"][0][0]),
                "…",
                approx(link["outer"][-1][1], True),
            )
        for model in r["models"]:
            print(
                "Разрешённые коэффициенты ·",
                ", ".join(model["allowed"]) or "∅",
                "·",
                model["status"],
            )
            if model["status"] == "COMPATIBLE" and model["allowed"] in r["minimum"]["supports"]:
                for k, v in model["equations"].items():
                    print(" ", k, "=", v)
        if minimum := r["minimum"]:
            print(
                "Минимум разрешённых коэффициентов среди подтверждённых моделей ·",
                minimum["count"],
                "· меньшие варианты исключены",
                minimum["certified"],
            )
        if plan := r["recommendation"]:
            print(
                "Цель ·",
                r["target"],
                "· следующий канал ·",
                plan["next"],
                "· минимакс подтверждён",
                plan["minimax_certified"],
            )
            for name, b in plan["bounds"].items():
                print(
                    " ",
                    name,
                    "· худший диаметр от",
                    approx(b["lower"]),
                    "до",
                    approx(b["upper"], True),
                )
        if show:
            print("Поиск ·", r["search"])
            for k, ranges in r["predictions"].items():
                print(
                    k,
                    "· возможные показания с учётом ошибок ·",
                    ", ".join(f"[{approx(a)}, {approx(b, True)}]" for a, b in ranges),
                )
        return
    if "parameter" in r:
        print(r["parameter"], "· не исключены", r["outer"])
        print("Совместимость подтверждена ·", r["inner"])
        if r["recommendation"]:
            info = r["recommendation"]
            print(
                "Следующая проба ·",
                info["next"],
                "· минимакс подтверждён",
                info["minimax_certified"],
            )
            for name, v in info["bounds"].items():
                print(" ", name, "· худший диаметр от", v["lower"], "до", v["upper"])
        return
    if show:
        for name, preds in run.predictions.items():
            for label, v in preds.items():
                low, high = decimal(v.lo, upper=False), decimal(v.hi, upper=True)
                print(" ", name, label, "·", f"[{low}, {high}]")
    print("Не исключены ·", ", ".join(r["survivors"]) or "нет")
    print("Совместимость подтверждена ·", ", ".join(r["confirmed_compatible"]) or "нет")
    if r["plan"]:
        plan = r["plan"]
        print("Измерить ·", ", ".join(plan["probes"]), "· стоимость", plan["cost"])
        if r["optimal_cost"]:
            print("Меньшая стоимость исключена")
    for pair in r["pairs"]:
        print(*pair["models"], "·", pair["status"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas measure",
        description="Выбор измерений при погрешностях и общей калибровке",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("model", nargs="?", type=Path)
    src.add_argument("--replay", type=Path)
    src.add_argument("--resume", type=Path, help="Перепроверить отчёт и добавить показания")
    src.add_argument(
        "--follow",
        type=Path,
        help="Следовать сохранённой стратегии по показаниям в порядке измерений",
    )
    parser.add_argument("--read", action="append", default=[], metavar="NAME=VALUE")
    parser.add_argument("--bounds", action="store_true")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.replay and (args.read or args.json):
        parser.error("Для добавления данных используйте --resume")
    if args.resume and not args.read:
        parser.error("Добавьте показание через --read")
    if args.follow and (args.verify or args.emit or args.bounds):
        parser.error("Для проверки или вывода границ используйте --replay")
    origin = args.model or args.resume or args.replay or args.follow
    for dest, suffix in ((args.json, ".json"), (args.emit, ".lean")):
        if dest and (dest.suffix != suffix or dest.resolve() == origin.resolve()):
            parser.error("Нужен отдельный выходной файл " + suffix)
    try:
        if args.follow:
            from .adaptive import follow

            progress = follow(replay(args.follow), args.read)
            print(progress["status"], "· затраты", progress["spent"])
            print("Не исключены ·", ", ".join(progress["survivors"]) or "нет")
            if progress["next"]:
                print("Измерить ·", progress["next"])
            if args.json:
                write_file(args.json, encode(progress))
            if progress["status"] == "UNRESOLVED":
                return 3
            return 2 if progress["status"] == "REJECTED" else 0
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            data = replay(args.resume).report["input"] if args.resume else load(args.model)
            run = experiment(with_readings(data, args.read) if args.read else data)
        summary(run, args.bounds)
        if args.verify or args.emit:
            source = run.certificate()
            if "two_step" in run.report:
                print("Область доказательства · критические ошибки для двух проб")
            elif "adaptive" in run.report:
                print("Область доказательства · фиксированный план")
            if args.verify:
                from .lean import verify
                from .measure_lean import THEOREM

                print("LEAN_VERIFIED ·", ", ".join(verify(source, theorem=THEOREM)))
            if args.emit:
                write_file(args.emit, source)
        if args.json:
            write_file(args.json, encode(run.report))
        if args.replay or run.report["status"] in ("PLANNED", "RETAINED", "ENCLOSED"):
            return 0
        return 3 if run.report["status"] == "UNRESOLVED" else 2
    except (
        ValueError,
        TypeError,
        ArithmeticError,
        RuntimeError,
        OSError,
        sp.PolynomialError,
    ) as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1
