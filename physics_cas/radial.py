"""Command line for local forward experiments and inverse metric reconstruction."""

import argparse
import json
import re
import sys
import tomllib
from itertools import combinations
from pathlib import Path

import sympy as sp

from . import frames
from .expressions import Expressions, symbols
from .lab import encode, write_file
from .profiles import from_theory, infer_rate, infer_rational, read_profiles
from .spherical import Shell, integrate
from .taylor import Jet
from .tomography import Measurement, reconstruct

FORMAT = "physics-cas/radial/1"
SCOPE = (
    "Local static spherical Einstein-frame Taylor coefficients in areal radius. "
    "Canonical scalar anchored at zero. Gauge fluxes fixed. No global continuation, "
    "horizon conditions, convergence radius or error model."
)


def check_order(n):
    if type(n) is not int or not 3 <= n <= 20:
        raise ValueError("Порядок геометрии должен быть от 3 до 20")
    return n


def number(x):
    return Expressions(()).parse(x)


def coefficient(x):
    # Metric coefficients from a previous run can exceed the expression language's
    # small literal limit. Accept only integer ratios here, never symbolic input.
    if not isinstance(x, str) or not re.fullmatch(r"-?[0-9]{1,1500}(/[1-9][0-9]{0,1499})?", x):
        raise ValueError("Для рядов нужны строки с целыми числами или дробями")
    return sp.Rational(x)


def entries(table):
    if not isinstance(table, dict) or not 1 <= len(table) <= 24:
        raise ValueError("Ожидалось от одной до 24 записей")
    symbols(list(table))
    return sorted(table.items())


def load(path):
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    if "frames" in data:
        name = data["frames"]
        if not isinstance(name, str):
            raise TypeError("Укажите путь к отчёту frames")
        data["frames"] = frames.replay(path.parent / name).report["input"]
    table = data.get("models", {})
    if isinstance(table, str):
        library = json.loads((path.parent / table).read_text(encoding="utf-8"))
        if (
            not isinstance(library, dict)
            or set(library) != {"dimension", "models"}
            or library["dimension"] != data.get("dimension")
        ):
            raise ValueError("Проверьте размерность и формат библиотеки")
        data["models"] = library["models"]
    return data


def models(data, d, order):
    result = {}
    if "frames" in data:
        run = frames.experiment(data["frames"])
        index = data.get("pair", 1)
        if type(index) is not int or not 1 <= index <= len(run.results):
            raise ValueError("Проверьте номер пары frames")
        a, b, _ = run.results[index - 1]
        if a.dimension != d:
            raise ValueError("Различные размерности frames и radial")
        result = {"left": from_theory(a, order), "right": from_theory(b, order)}
    elif "pair" in data:
        raise ValueError("Номер пары требует frames")
    if "models" in data:
        for name, spec in entries(data["models"]):
            if name in result:
                raise ValueError("Повтор имени модели frames")
            result[name] = read_profiles(d, spec, order)
    if not result:
        raise ValueError("Нужны models или frames")
    return result


def difference(a, b):
    delta = a - b
    k = delta.first
    return None if k is None else {"order": k, "difference": str(delta.c[k])}


def compare(results):
    return [
        {
            "models": [i, j],
            "gaps": {k: difference(v, getattr(results[j], k)) for k, v in vars(results[i]).items()},
        }
        for i, j in combinations(results, 2)
    ]


def shell(d, spec):
    if (
        not isinstance(spec, dict)
        or set(spec) - {"radius", "electric", "magnetic", "norm", "slope"}
        or not {"radius", "norm", "slope"} <= set(spec)
    ):
        raise ValueError("Для опыта нужны radius, norm и slope")
    return Shell(
        d,
        number(spec["radius"]),
        number(spec.get("electric", "0")),
        number(spec.get("magnetic", "0")),
    )


def forward(data):
    if set(data) - {"dimension", "order", "models", "scenes", "frames", "pair"}:
        raise ValueError("Неизвестный ключ прямого опыта")
    d, order = data.get("dimension"), check_order(data.get("order", 12))
    scenarios = entries(data.get("scenes"))
    shells = {key: shell(d, row) for key, row in scenarios}
    laws = models(data, d, order)
    results = {}
    for key, row in scenarios:
        solutions = {
            name: integrate(shells[key], number(row["norm"]), number(row["slope"]), law, order)
            for name, law in laws.items()
        }
        results[key] = {
            "predictions": {name: sol.describe() for name, sol in solutions.items()},
            "pairs": compare(solutions),
        }
    return {
        "mode": "forward",
        "status": "LOCAL",
        "order": order,
        "profiles": {name: law.describe() for name, law in laws.items()},
        "scenes": results,
    }


def metric_only(report, name):
    """No action, field, gradient, candidate identity or comparison result leaves here."""
    if report["mode"] != "forward" or name not in report["profiles"]:
        raise ValueError("Для экспорта выберите имя рассчитанной модели")
    data = report["input"]
    measurements = {}
    for key, scene in report["scenes"].items():
        sh = shell(data["dimension"], data["scenes"][key])
        pred = scene["predictions"][name]
        measurements[key] = {
            "radius": str(sh.radius),
            "electric": str(sh.electric),
            "magnetic": str(sh.magnetic),
            "norm": pred["norm"],
            "lapse": pred["lapse"],
        }
    return {"dimension": data["dimension"], "measurements": measurements}


def measure(d, row, order):
    if not isinstance(row, dict) or set(row) != {"radius", "electric", "magnetic", "norm", "lapse"}:
        raise ValueError("Ожидались radius, electric, magnetic, norm и lapse")
    sh = Shell(d, *(coefficient(row[k]) for k in ("radius", "electric", "magnetic")))
    jets = []
    for name in ("norm", "lapse"):
        seq = row[name]
        if not isinstance(seq, list):
            raise TypeError("Для метрики нужны массивы коэффициентов")
        check_order(len(seq) - 1)
        v = Jet(tuple(map(coefficient, seq)))
        jets.append(v if order is None else v.cut(check_order(order)))
    return Measurement(sh, *jets)


def hypotheses(gauge):
    x = sp.Symbol("phi")
    model = infer_rational(gauge, x)
    if model is not None:
        yield (
            {"action": {"gauge": str(model)}},
            {
                "kind": "rational",
                "fit_through": gauge.order - 2,
                "checked_through": gauge.order,
            },
        )
    if gauge.order >= 4 and gauge.c[1]:
        rate = gauge.derivative() / gauge
        if not any(rate.c[1:]):
            spec = {
                "initial": {"g": str(gauge.c[0])},
                "derivative": {"g": f"({rate.c[0]})*g"},
                "gauge": "g",
            }
            yield (
                {"flow": {**spec, "energy": "0"}},
                {
                    "kind": "exponential",
                    "rate": str(rate.c[0]),
                    "fit_through": 0,
                    "checked_through": rate.order,
                },
            )
    for fit in infer_rate(gauge):
        relation = {k: v for k, v in fit.items() if k != "gauge_flow"}
        yield {"flow": fit["gauge_flow"]}, {"kind": "log_rate", **relation}


def learning(branch, observations):
    """Close the candidate with a potential and recompute every input metric."""
    if branch.gauge is None:
        return []
    first = observations[0]
    learned = []
    for model, relation in hypotheses(branch.gauge):
        dim = first.shell.dimension
        try:
            G = read_profiles(dim, model, first.order).gauge
        except ValueError:
            continue
        if G.cut(branch.gauge.order) != branch.gauge:
            raise ArithmeticError("Предложенная связь расходится с исходными коэффициентами")
        # This fixes the remaining potential coefficient conditionally on the hypothesis.
        V = first.total - first.factor * first.shell.weight(G)
        key = next(iter(model))
        var = sp.Symbol("s" if key == "flow" else "phi")
        potential = infer_rational(V, var)
        fit = "rational"
        if potential is None:
            potential = sum(v * var**i for i, v in enumerate(V.c))
            fit = "polynomial_extension"
        model[key]["energy"] = str(potential)
        try:
            guess = read_profiles(dim, model, first.order)
        except ValueError:
            # A large continuation can exceed the public expression language.
            continue
        for obs in observations:
            obs.check(guess)
        learned.append(
            {"relation": relation, "energy_fit": fit, "model": model, "status": "HYPOTHESIS"}
        )
    return learned


def observations_from(data):
    if (
        not isinstance(data, dict)
        or "measurements" not in data
        or set(data) - {"dimension", "order", "measurements"}
    ):
        raise ValueError("Обратный расчёт принимает только геометрию и заряды")
    observations = {
        k: measure(data.get("dimension"), row, data.get("order"))
        for k, row in entries(data["measurements"])
    }
    if len({m.order for m in observations.values()}) != 1:
        raise ValueError("Укажите общий порядок сравнения")
    return observations


def assess(data):
    """Use only the anchor and gradient from the new geometry as Cauchy data. Never refit."""
    if set(data) != {"library", "sample"}:
        raise ValueError("Нужны библиотека и наблюдения")
    sample, laws = data["sample"], data["library"]
    observations = observations_from(sample)
    if (
        not isinstance(laws, dict)
        or set(laws) != {"dimension", "models"}
        or laws["dimension"] != sample["dimension"]
    ):
        raise ValueError("Проверьте размерность и формат библиотеки")
    order = next(iter(observations.values())).order
    results = {}
    for name, spec in entries(laws["models"]):
        model = read_profiles(laws["dimension"], spec, order)
        gaps = {}
        for key, o in observations.items():
            solution = integrate(o.shell, o.norm.c[0], o.scalar.c[1], model, order)
            gaps[key] = {
                "norm": difference(solution.norm, o.norm),
                "lapse": difference(solution.lapse, o.lapse - o.lapse.c[0]),
            }
        first = min((v["order"] for row in gaps.values() for v in row.values() if v), default=None)
        results[name] = {"first_failure": first, "gaps": gaps}
    survivors = [name for name, v in results.items() if v["first_failure"] is None]
    return {
        "mode": "test",
        "status": "MATCH" if survivors else "REJECTED",
        "order": order,
        "survivors": survivors,
        "models": results,
        "initial_data": "N(0), h(0) and positive s'(0) from the metric at each anchor",
    }


def inverse(data):
    observations = observations_from(data)
    group = tuple(observations.values())
    fit = reconstruct(group)
    branches = []
    for b in fit.branches:
        branches.append(
            {
                "gauge": None if b.gauge is None else b.gauge.strings(),
                "energy": b.energy.strings(),
                "free_tail": None if b.free_tail is None else list(map(str, b.free_tail)),
                "polynomial_witness": b.witness.describe(),
                "hypotheses": learning(b, group),
            }
        )
    return {
        "mode": "inverse",
        "status": fit.status,
        "order": group[0].order,
        "orientation": "s increasing in each measurement at the same scalar anchor",
        "observations": {
            name: {
                "slope": str(obs.scalar.c[1]),
                "weight": obs.weight.strings(),
                "total": obs.total.strings(),
                "single_status": obs.branches[0],
            }
            for name, obs in observations.items()
        },
        "branches": branches,
    }


def experiment(data):
    if not isinstance(data, dict):
        raise TypeError("Нужна спецификация опыта")
    if "sample" in data:
        result = assess(data)
    else:
        result = inverse(data) if "measurements" in data else forward(data)
    return {"format": FORMAT, "scope": SCOPE, "sympy": sp.__version__, "input": data, **result}


def replay(path):
    saved = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(saved, dict) or saved.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    report = experiment(saved.get("input"))
    if encode(saved) != encode(report):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return report


def library(report):
    models = {
        f"branch{i}_{item['relation']['kind']}_{j}": item["model"]
        for i, branch in enumerate(report.get("branches", []), 1)
        for j, item in enumerate(branch["hypotheses"], 1)
    }
    if not models:
        raise ValueError("Нет доступных гипотез для экспорта")
    entries(models)
    return {"dimension": report["input"]["dimension"], "models": models}


def summary(report, series):
    print(report["status"], "· порядок геометрии", report["order"])
    if report["mode"] == "test":
        for name, detail in report["models"].items():
            if detail["first_failure"] is None:
                print(name, "· совпадение до заданного порядка")
            else:
                print(name, "· первое расхождение при степени", detail["first_failure"])
                for key, row in detail["gaps"].items():
                    for channel, gap in row.items():
                        if gap:
                            print(
                                " ",
                                key,
                                channel,
                                "· порядок",
                                gap["order"],
                                "· разность",
                                gap["difference"],
                            )
        return
    if report["mode"] == "inverse":
        for i, br in enumerate(report["branches"], 1):
            print("Ветвь", i, "· G", br["gauge"], "· U", br["energy"])
            if br["free_tail"] is not None:
                print(
                    "  U старшего порядка · коэффициенты по свободному параметру", br["free_tail"]
                )
            for guess in br["hypotheses"]:
                rel = guess["relation"]
                if rel["kind"] == "rational":
                    print("  Гипотеза · G =", guess["model"]["action"]["gauge"])
                    continue
                if rel["kind"] == "exponential":
                    print("  Гипотеза · G'/G =", rel["rate"])
                    continue
                a, b, c, d = rel["coefficients"]
                k = rel["power"]
                print(f"  Гипотеза · (G'/G)^2 = ({a} + ({b}) G^{k}) / ({c} + ({d}) G^{k})")
        return
    for name, row in report["scenes"].items():
        print(name)
        if series or not row["pairs"]:
            for model, values in row["predictions"].items():
                for key, seq in values.items():
                    if series or key == "norm":
                        print(" ", model, key, *seq)
        for pair in row["pairs"]:
            print(" ", *pair["models"])
            for key, gap in pair["gaps"].items():
                if gap:
                    print("   ", key, "· порядок", gap["order"], "· разность", gap["difference"])
            if not any(pair["gaps"].values()):
                print("    Ряды совпадают до заданного порядка")


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas radial",
        description="Нелинейный отклик и восстановление действия по метрике",
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("model", nargs="?", type=Path)
    source.add_argument("--infer", type=Path, help="Только ряды метрики и заряды")
    source.add_argument("--replay", type=Path)
    parser.add_argument("--order", type=int)
    parser.add_argument(
        "--only", action="append", help="Выбрать наблюдение из --infer, можно несколько"
    )
    parser.add_argument("--json", type=Path)
    parser.add_argument("--metric", nargs=2, metavar=("MODEL", "FILE.json"))
    parser.add_argument("--library", type=Path, help="Сохранить найденные модели")
    parser.add_argument(
        "--test", type=Path, help="Проверить библиотеку на данных --infer без подгонки моделей"
    )
    parser.add_argument("--series", action="store_true")
    args = parser.parse_args(argv)
    if args.replay and (args.order is not None or args.json or args.only):
        parser.error("Нельзя изменять вход при воспроизведении")
    if (args.only or args.test) and not args.infer:
        parser.error("--only и --test требуют --infer")
    origin = args.model or args.infer or args.replay
    metric = Path(args.metric[1]) if args.metric else None
    paths = {origin.resolve()}
    if args.test:
        paths.add(args.test.resolve())
    for path in (args.json, metric, args.library):
        if path:
            if path.suffix != ".json" or path.resolve() in paths:
                parser.error("Нужны разные выходные файлы .json")
            paths.add(path.resolve())
    try:
        if args.replay:
            report = replay(args.replay)
            print("REPRODUCED")
        else:
            if args.infer:
                data = json.loads(args.infer.read_text(encoding="utf-8"))
                if not isinstance(data, dict) or not isinstance(data.get("measurements"), dict):
                    raise ValueError("Ожидались наблюдения метрики")
                if args.only:
                    table = data["measurements"]
                    if set(args.only) - set(table):
                        raise ValueError("Неизвестное наблюдение")
                    data["measurements"] = {k: table[k] for k in args.only}
            else:
                data = load(args.model)
            if args.order is not None:
                data["order"] = args.order
            if args.test:
                data = {
                    "sample": data,
                    "library": json.loads(args.test.read_text(encoding="utf-8")),
                }
            report = experiment(data)
        outputs = {}
        if metric:
            outputs[metric] = metric_only(report, args.metric[0])
        if args.library:
            outputs[args.library] = library(report)
        if args.json:
            outputs[args.json] = report
        for path, content in outputs.items():
            write_file(path, encode(content))
        summary(report, args.series)
        return 0 if args.replay or report["status"] not in ("INCOMPATIBLE", "REJECTED") else 2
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
