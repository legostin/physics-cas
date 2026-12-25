"""Cross-experiment tests of long-range scalar exchange at linear order."""

import argparse
import json
import sys
import tomllib
from dataclasses import dataclass
from functools import partial
from pathlib import Path

import sympy as sp

from . import falsify, matter
from .bands import ZERO, Band, Region, Unbounded, dot, scale
from .curvature import phi
from .exchange_lean import ExchangeProof
from .expressions import Expressions, symbols
from .frames import read_theory
from .lab import encode, write_file
from .materials import compile_materials, pair
from .responses import (
    Reading,
    bilinear_range,
    circuits,
    decode,
    directions,
    linked,
    minors,
    residual,
)
from .synthesis import certificate, limits, sparse, vector

FORMAT = "physics-cas/exchange/1"


@dataclass
class Run:
    report: dict
    proof: ExchangeProof

    def certificate(self):
        if not self.proof.claims:
            raise ValueError("Нет завершённых вычислений для сертификата")
        return self.proof.finish()


def _table(data, name, limit):
    if not isinstance(data, dict) or len(data) > limit:
        raise ValueError(f"Требуется таблица {name} из не более чем {limit} записей")
    return sorted(data.items())


def _weights(source, charges):
    if isinstance(source, str):
        source = {source: "1"}
    entries = _table(source, "source", len(charges))
    if not entries or set(source) - set(charges):
        raise ValueError("Укажите известные источники")
    weights = {s: Expressions(()).parse(v) for s, v in entries}
    if not all(weights.values()):
        raise ValueError("Удалите нулевые веса источников")
    return weights


def _bounds(values):
    a, b = Expressions(()).vector(values, 2)
    if a > b:
        raise ValueError("Перепутаны границы")
    return a, b


def _reading(name, item, channels, forecast=False, materials=None):
    if not isinstance(item, dict):
        raise TypeError("Для каждого опыта нужна таблица")
    meta = {"source", "omit" if forecast else "band"}
    kinds = set(item) - meta
    if len(kinds) != 1 or not kinds <= {"fall", "clock", "response", "pair"}:
        raise ValueError("Укажите ровно один вектор fall, clock, pair или response")
    kind = kinds.pop()
    row = item[kind]
    source = item.get("source")
    symbols([name])
    symbols([source])
    bounds = (ZERO, ZERO) if forecast else _bounds(item.get("band"))
    if kind == "pair":
        return Reading(name, source, Band(pair(row, materials or {}), *bounds))
    if not isinstance(row, dict) or not row or set(row) - set(channels):
        raise ValueError("Проверьте каналы чувствительности")
    # U = +GM/(rc²). Input fall sensitivities are ΔQ, clock sensitivities are
    # ∂ ln(f1/f2) / ∂ ln X. Output units are 10^15 η and 10^12 d ln(f1/f2)/dU.
    factor = {"fall": 1000, "clock": -1, "response": 1}[kind]
    coefficients = Expressions(()).vector([row.get(c, "0") for c in channels])
    return Reading(name, source, Band(scale(coefficients, factor), *bounds))


def action_slopes(spec, channels, groups):
    if (
        not isinstance(spec, dict)
        or set(spec) - {"action", "constants", "masses"}
        or not isinstance(spec.get("masses"), dict)
        or set(spec["masses"]) != set(groups)
        or not isinstance(spec.get("constants", {}), dict)
        or set(spec.get("constants", {})) != set(channels) - {"alpha"}
    ):
        raise ValueError("Задайте действие, массы всех источников и функции каналов кроме alpha")
    theory = read_theory(4, spec.get("action"))
    x = theory.variable
    if theory.V != 0:
        raise ValueError("Для дальнодействующей модели требуется нулевой потенциал")
    metric = theory.metric.subs(x, 0)
    env = Expressions((phi,))

    def slope(f):
        if f.subs(x, 0) <= 0:
            raise ValueError("Логарифмическая производная требует положительного фона")
        return (f.diff(x) / f).subs(x, 0)

    def derivative(expr):
        return slope(env.parse(expr).subs(phi, x + theory.anchor))

    alpha = -slope(theory.Z)
    slopes = tuple(alpha if c == "alpha" else derivative(spec["constants"][c]) for c in channels)
    masses = {s: derivative(spec["masses"][s]) - slope(theory.B) / 2 for s in groups}
    if any(g.subs(phi, theory.anchor) == 0 for g in env.nonzero):
        raise ValueError("Функция материи не определена на фоне")
    return metric, slopes, masses


def _action(spec, channels, groups, ratios, proof):
    metric, slopes, masses = action_slopes(spec, channels, groups)
    points = {s: scale(slopes, 2 * 10**12 * m / metric) for s, m in masses.items()}
    readings = [r for group in groups.values() for r in group]
    values = {r.name: dot(r.band.row, points[r.source]) for r in readings}
    rejected = [r.name for r in readings if not r.accepts(points[r.source])]
    proof.action(metric, slopes, masses, readings, values)
    violations = None
    if ratios:
        ref = next(s for s, bounds in ratios.items() if bounds == (1, 1))
        violations = []
        for s, (lo, hi) in ratios.items():
            a, b = sorted((lo * masses[ref], hi * masses[ref]))
            if not a <= masses[s] <= b:
                violations.append(s)
    return {
        "metric": str(metric),
        "log_slopes": vector(slopes),
        "mass_slopes": {s: str(m) for s, m in masses.items()},
        "responses": {s: vector(p) for s, p in points.items()},
        "predictions": {k: str(v) for k, v in values.items()},
        "outside_bands": rejected,
        "outside_ratios": violations,
    }


def _status(region, proof):
    proof.feasible(region)
    if region.point is None:
        return {"feasible": False, "contradiction": sparse(region.contradiction)}
    return {"feasible": True, "point": vector(region.point)}


def _source(n, readings, proof):
    relations = []
    for group, coeff in circuits(readings):
        proof.relation(group, coeff)
        lo, hi = residual(group, coeff)
        relations.append(
            {
                "coefficients": {r.name: c for r, c in zip(group, coeff, strict=True)},
                "residual": vector((lo, hi)),
                "contains_zero": bool(lo <= 0 <= hi),
            }
        )
    region = Region(n, [r.band for r in readings])
    return {**_status(region, proof), "relations": relations}


def _shared(n, groups, proof):
    relations = []
    for terms in minors(groups):
        proof.minor(terms)
        lo, hi = bilinear_range(terms)
        relations.append(
            {
                "products": [[x.name, y.name, c] for x, y, c in terms],
                "residual": vector((lo, hi)),
                "contains_zero": bool(lo <= 0 <= hi),
            }
        )
    branches = []
    for signs, region, factors in directions(n, groups):
        if signs:
            branches.append({"signs": signs, **_status(region, proof)})
        if factors is not None:
            proof.shared_witness(groups, region.point[:n], factors)
            return {
                "feasible": True,
                "relations": relations,
                "branches": branches,
                "direction": vector(region.point[:n]),
                "strengths": {s: str(v) for s, v in factors.items()},
            }
    return {"feasible": False, "branches": branches, "relations": relations}


def _forecast(region, row, proof, unpack=None):
    if region.point is None:
        return _status(region, proof)
    result = region.project(row)
    proof.interval(region, row, result)
    record = {"feasible": True, "bounds": limits(result), **certificate(result)}
    if isinstance(result, Unbounded):
        record["point"] = vector(region.point)
        if unpack:
            unpack(region.point)
    elif unpack:
        for name, edge in (("lower", result.lo), ("upper", result.hi)):
            base, ratios = unpack(edge.point)
            record[name].update(base=vector(base), ratios={s: str(v) for s, v in ratios.items()})
    return record


def experiment(data):
    if isinstance(data, dict) and set(data) in ({"continuation"}, {"kernel"}):
        from .continuation import solve

        return solve(data)
    if isinstance(data, dict) and set(data) == {"relations"}:
        from .relations import solve

        return solve(data)
    # Mediator designs also have a [probes] table of candidate experiments.
    if isinstance(data, dict) and set(data) == {"channels", "probes"}:
        from .probes import solve

        return solve(data)
    if isinstance(data, dict) and "structure" in data:
        from .structure import solve

        return solve(data)
    if isinstance(data, dict) and "portals" in data:
        from .portals import solve

        return solve(data)
    if isinstance(data, dict) and "transfer" in data:
        from .transfer import solve

        return solve(data)
    if isinstance(data, dict) and "mixtures" in data:
        from .mixtures import solve

        return solve(data)
    if isinstance(data, dict) and "layered" in data:
        from .layered import solve

        return solve(data)
    if isinstance(data, dict) and "spectra" in data:
        from .spectra import solve

        return solve(data)
    if isinstance(data, dict) and "currents" in data:
        from .currents import solve

        return solve(data)
    if isinstance(data, dict) and "mediators" in data:
        from .mediators import solve

        return solve(data)
    if isinstance(data, dict) and "network" in data:
        from .network import solve

        return solve(data)
    if not isinstance(data, dict) or set(data) - {
        "channels",
        "observations",
        "forecasts",
        "ratios",
        "models",
        "composition",
        "design",
        "materials",
    }:
        raise ValueError("Проверьте поля эксперимента exchange")
    channels = data.get("channels")
    if not 1 <= len(symbols(channels)) <= 8:
        raise ValueError("Ожидается от одного до восьми каналов")
    n = len(channels)
    materials = compile_materials(data["materials"], channels) if "materials" in data else {}
    readings = [
        _reading(name, item, channels, materials=materials)
        for name, item in _table(data.get("observations"), "observations", 32)
    ]
    if not readings:
        raise ValueError("Нужно хотя бы одно наблюдение")
    sources = sorted({r.source for r in readings})
    groups = {s: [r for r in readings if r.source == s] for s in sources}
    proof = ExchangeProof()
    report = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "input": data,
        "channels": channels,
        "source_order": sources,
        "rows": {r.name: vector(r.band.row) for r in readings},
        "independent": {s: _source(n, rs, proof) for s, rs in groups.items()},
        "shared": _shared(n, groups, proof),
        "forecasts": {},
        "models": {},
    }
    charges = None
    if materials:
        report["materials"] = {k: vector(v) for k, v in materials.items()}
    if "composition" in data:
        if "ratios" in data or "models" in data:
            raise ValueError("Проверяйте закон состава отдельно от заданных отношений или масс")
        charges = matter.sources(data["composition"], channels, groups, materials)
        report["source_charges"] = {k: vector(v) for k, v in charges.items()}
        report["composition"] = matter.analyze(charges, groups, proof)
        report["invisible_shifts"] = matter.invisible(charges, groups, proof)
    ratios = None
    if "ratios" in data:
        ratios = {s: _bounds(v) for s, v in _table(data["ratios"], "ratios", 12)}
        if (
            set(ratios) != set(groups)
            or (1, 1) not in ratios.values()
            or any(lo <= 0 for lo, _ in ratios.values())
        ):
            raise ValueError("Нужны положительные отношения для всех источников и опора [1,1]")
        ref = next(s for s, v in ratios.items() if v == (1, 1))
        region = linked(n, groups, ratios, ref)
        report["linked"] = {"reference": ref, **_status(region, proof)}
        if region.point is not None:
            decode(n, groups, ratios, ref, region.point)

    candidates = {}
    for name, item in _table(data.get("forecasts", {}), "forecasts", 16):
        request = _reading(name, item, channels, True, materials)
        omit = item.get("omit", [])
        if (
            not isinstance(omit, list)
            or not all(isinstance(k, str) for k in omit)
            or set(omit) - set(data["observations"])
        ):
            raise ValueError("В omit перечислите исключаемые наблюдения")
        target, row = request.source, request.band.row
        if not omit and name not in data["observations"]:
            candidates[name] = request
        if target not in groups:
            raise ValueError("Источник прогноза отсутствует в observations")
        training = {s: [r for r in rs if r.name not in omit] for s, rs in groups.items()}
        local = Region(n, [r.band for r in training[target]])
        record = {"row": vector(row), "local": _forecast(local, row, proof)}
        if charges:
            record["composition"] = matter.analyze(charges, training, proof, request)
        if ratios:
            region = linked(n, training, ratios, target)
            record["linked"] = _forecast(
                region,
                row + (ZERO,) * len(groups),
                proof,
                partial(decode, n, training, ratios, target),
            )
        report["forecasts"][name] = record
    if "design" in data:
        report["design"] = falsify.plan(
            data["design"], report["forecasts"], candidates, groups, charges, proof
        )
    for name, spec in _table(data.get("models", {}), "models", 12):
        report["models"][name] = _action(spec, channels, groups, ratios, proof)
    return Run(report, proof)


def replay(path):
    saved = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(saved, dict) or saved.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    run = experiment(saved.get("input"))
    if encode(run.report) != encode(saved):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return run


def _union(segments):
    parts = []
    for segment in segments:
        a, b = segment["lower"], segment["upper"]
        parts.append(
            ("[" if a["included"] else "(")
            + (a["value"] or "−∞")
            + ", "
            + (b["value"] or "+∞")
            + ("]" if b["included"] else ")")
        )
    return " ∪ ".join(parts) or "несовместимо"


def summary(report):
    if "continuation" in report or "kernel" in report:
        from .continuation import summary as continuation_summary

        return continuation_summary(report)
    if "relations" in report:
        from .relations import summary as relation_summary

        return relation_summary(report)
    if "probes" in report and "mediators" not in report:
        from .probes import summary as probes_summary

        return probes_summary(report)
    if "structure" in report:
        from .structure import summary as structure_summary

        return structure_summary(report)
    if "portals" in report:
        from .portals import summary as portals_summary

        return portals_summary(report)
    if "transfer" in report:
        from .transfer import summary as transfer_summary

        return transfer_summary(report)
    if "mixtures" in report:
        from .mixtures import summary as mixture_summary

        return mixture_summary(report)
    if "layered" in report:
        from .layered import summary as layered_summary

        return layered_summary(report)
    if "spectra" in report:
        from .spectra import summary as spectral_summary

        return spectral_summary(report)
    if "currents" in report:
        from .currents import summary as current_summary

        return current_summary(report)
    if "mediators" in report:
        from .mediators import summary as mediation_summary

        return mediation_summary(report)
    if "network" in report:
        print(
            "Общая модель ·",
            report["network"]["status"],
            "· источников",
            len(report["source_order"]),
        )
        if "example" in report["network"]:
            print("Полей в примере ·", len(report["network"]["example"]["modes"]))
        for name, item in report["forecasts"].items():
            print(
                name,
                "·",
                item["status"],
                "·",
                _union(item["intervals"]) if "intervals" in item else item.get("rays", ""),
            )
        for item in report["links"]:
            expr = " + ".join(f"({v})·{k}" for k, v in item["coefficients"].items())
            print(
                "Связь ·",
                expr,
                "·",
                item["status"],
                _union(item["intervals"]) if "intervals" in item else "",
            )
        return
    for source, item in report["independent"].items():
        print(source, "· совместимость", item["feasible"])
        for law in item["relations"]:
            expr = " ".join(f"{v:+}·{k}" for k, v in law["coefficients"].items())
            print(" ", expr, "= 0 · остаток в", law["residual"])
    print("Общее направление при свободных зарядах ·", report["shared"]["feasible"])
    for law in report["shared"]["relations"]:
        expr = " ".join(f"{c:+}·{x}·{y}" for x, y, c in law["products"])
        print(" ", expr, "= 0 · остаток в", law["residual"])
    if "linked" in report:
        print("С заданными отношениями зарядов ·", report["linked"]["feasible"])
    if "composition" in report:
        count = report["composition"]["minimum"]
        print("Общий закон состава · минимум полей", count if count is not None else "нет решения")
        for shift in report["invisible_shifts"]:
            print(
                "Невидимый сдвиг связей ·",
                shift["axis"],
                "· универсальный член",
                shift["universal"],
            )
    for name, cases in report["forecasts"].items():
        for scope in ("local", "linked"):
            if scope in cases:
                bounds = cases[scope].get("bounds")
                label = "вся прямая" if bounds == [None, None] else bounds or "несовместимо"
                print(name, "·", scope, "·", label)
        if "composition" in cases:
            for mode in ("single", "any"):
                print(name, "·", mode, "·", _union(cases["composition"][mode]))
    if "design" in report:
        print(
            "Проверка гипотезы одного поля ·", report["design"]["winners"] or "нет подходящей пробы"
        )
        for name, result in report["design"]["probes"].items():
            print(
                name,
                "· различающие показания",
                _union(result["readouts"]) if result["readouts"] else "нет",
            )
    for name, model in report["models"].items():
        print(name, "· вне полос", model["outside_bands"] or "нет")
        if model["outside_ratios"]:
            print("  За пределами отношений зарядов", model["outside_ratios"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas exchange",
        description="Общие связи часов, свободного падения и других линейных откликов",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("model", nargs="?", type=Path, help="Эксперимент TOML")
    src.add_argument("--replay", type=Path, metavar="FILE.json")
    src.add_argument(
        "--audit-continuation",
        type=Path,
        metavar="FILE.json",
        help="Проверить границы продолжения без оптимизатора",
    )
    src.add_argument(
        "--audit-relations",
        type=Path,
        metavar="FILE.json",
        help="Проверить сертификаты связей между функциями без оптимизатора",
    )
    src.add_argument(
        "--audit-portals",
        type=Path,
        metavar="FILE.json",
        help="Проверить сертификаты portals без оптимизатора",
    )
    parser.add_argument("--json", type=Path, metavar="FILE.json")
    parser.add_argument("--emit", type=Path, metavar="FILE.lean")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if (args.audit_portals or args.audit_relations or args.audit_continuation) and (
        args.json or args.emit or args.verify
    ):
        parser.error("Для вывода файлов и Lean используйте --replay")
    if args.replay and args.json:
        parser.error("При воспроизведении отчёт сохранять нельзя")
    for dest, suffix in ((args.json, ".json"), (args.emit, ".lean")):
        if dest and (
            dest.suffix != suffix or dest.resolve() == (args.replay or args.model).resolve()
        ):
            parser.error("Проверьте выходной файл " + suffix)
    try:
        if args.audit_continuation:
            from .continuation import audit

            summary(audit(args.audit_continuation))
            print("CERTIFICATES_CHECKED")
            return 0
        if args.audit_relations:
            from .relation_audit import audit

            summary(audit(args.audit_relations))
            print("CERTIFICATES_CHECKED")
            return 0
        if args.audit_portals:
            from .portal_audit import audit

            summary(audit(args.audit_portals))
            print("CERTIFICATES_CHECKED")
            return 0
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            run = experiment(tomllib.loads(args.model.read_text(encoding="utf-8")))
        summary(run.report)
        if args.json:
            write_file(args.json, encode(run.report))
        if args.emit or args.verify:
            source = run.certificate()
            if args.verify:
                from .lean import verify
                from .synthesis_lean import THEOREM

                print(
                    "LEAN_VERIFIED · Тождества и неравенства ·",
                    ", ".join(verify(source, theorem=THEOREM)),
                )
            if args.emit:
                write_file(args.emit, source)
        return 0
    except (
        TypeError,
        ValueError,
        ArithmeticError,
        OSError,
        RuntimeError,
        sp.PolynomialError,
    ) as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1
