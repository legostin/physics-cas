"""Local action comparison under conformal metric and scalar field changes."""

import argparse
import json
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

import sympy as sp

from . import compare
from .curvature import phi
from .expressions import Expressions
from .frame_maps import KEYS, Theory, match
from .lab import encode, write_file

FORMAT = "physics-cas/frames/1"


def read_theory(dim, spec):
    return action_domain(dim, spec)[0]


def action_domain(dim, spec):
    """Keep the original denominators even after simplifying the action."""
    if not isinstance(spec, dict) or set(spec) - {*KEYS, "anchor"}:
        raise ValueError("Проверьте функции действия и точку привязки")
    anchor = Expressions(()).parse(spec.get("anchor", "0"))
    env = Expressions((phi,))
    terms = [
        env.parse(spec.get(name, default))
        for name, default in zip(KEYS, ("1", "1", "1", "0"), strict=True)
    ]
    for guard in env.nonzero:
        v = guard.subs(phi, anchor)
        if v == 0 or not v.is_finite:
            raise ValueError("Исходное выражение не определено в точке привязки")
    return Theory.create(dim, anchor, terms), tuple(sorted(env.nonzero, key=str))


def from_system(system):
    if system.scalar.has(*system.axes):
        raise ValueError("Для автоматической привязки нужен постоянный скалярный фон")
    return Theory.create(len(system.axes), system.scalar, [getattr(system, key) for key in KEYS])


@dataclass(frozen=True)
class Run:
    report: dict
    results: tuple

    def certificate(self):
        from .frame_lean import generate

        return generate(self.results)


def experiment(data):
    if not isinstance(data, dict):
        raise TypeError("Нужна спецификация сравнения действий")
    order = data.get("order", 8)
    if type(order) is not int or not 1 <= order <= 16:
        raise ValueError("Порядок вывода ряда от 1 до 16")
    pairs, skipped = {}, []
    if set(data) - {"order"} == {"dimension", "left", "right"}:
        dim = data["dimension"]
        a, b = (read_theory(dim, data[side]) for side in ("left", "right"))
        pairs[a, b] = [{"labels": ["left", "right"]}]
    elif set(data) - {"order"} == {"comparison"}:
        source = compare.experiment(data["comparison"])
        for label, scene in source.report["settings"].items():
            if not scene["accessible_cells"]:
                continue
            for names in source.report["identical_profiles"]:
                origin = {"setting": label, "labels": names}
                try:
                    pair = tuple(from_system(source.profiles[label][name].system) for name in names)
                except ValueError as exc:
                    skipped.append({**origin, "reason": str(exc)})
                    continue
                pairs.setdefault(pair, []).append(origin)
    else:
        raise ValueError("Нужны dimension, left, right или встроенный опыт compare")
    results = []
    cases = []
    for (a, b), origins in pairs.items():
        result = match(a, b, order)
        results.append((a, b, result))
        cases.append({"origins": origins, **result.report})
    outcomes = {c["status"] for c in cases}
    status = (
        "INCOMPLETE"
        if skipped
        else "NO_PAIRS"
        if not cases
        else next(iter(outcomes))
        if len(outcomes) == 1
        else "MIXED"
    )
    return Run(
        {
            "format": FORMAT,
            "sympy": sp.__version__,
            "input": data,
            "scope": "Local analytic actions at the given anchors with B,J positive. Positive conformal metric factor, invertible scalar redefinition, Maxwell potential fixed, up to boundary terms.",
            "status": status,
            "order": order,
            "cases": cases,
            "skipped": skipped,
        },
        tuple(results),
    )


def replay(path):
    saved = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(saved, dict) or saved.get("format") != FORMAT:
        raise ValueError("Неизвестный формат отчёта")
    run = experiment(saved.get("input"))
    if encode(run.report) != encode(saved):
        raise ValueError("Повторный расчёт расходится с отчётом")
    return run


def summary(run, show_series=False):
    report = run.report
    print(report["status"], "· пар действий", len(report["cases"]))
    for case, (a, b, _) in zip(report["cases"], run.results, strict=True):
        print(*case["origins"][0]["labels"], "·", case["status"])
        for side, theory in (("left", a), ("right", b)):
            if show_series:
                from .frame_series import canonical

                order = report["order"]
                s = sp.Symbol("s")
                for channel, coeffs in canonical(theory, order)[0].items():
                    poly = sum(c * s**k for k, c in enumerate(coeffs))
                    print(" ", side, channel, "=", poly, f"+ O(s^{order + 1})")
            for name, kind in case[side]["canonical_class"].items():
                if kind == "transcendental":
                    print(" ", side, name, "· трансцендентный канонический профиль")
                elif kind == "algebraic":
                    print(" ", side, name, "· алгебраический канонический профиль")
        seen = set()
        for branch in case["branches"]:
            sign = branch["orientation"]
            kind = branch["test"]
            gap = branch["first_difference"]
            if kind == "algebraic":
                print(" ", sign, "· R(x,t) =", branch["evidence"]["branch"], "= 0")
                print("   φ₂ =", branch["evidence"]["right_field"], "· t(0) =", branch["slope"])
            elif kind == "quadrature":
                print(" ", sign, "· равенство канонических расстояний с указанным знаком")
            elif gap:
                print(
                    " ",
                    sign,
                    "·",
                    gap["channel"],
                    "· порядок",
                    gap["order"],
                    "· разность",
                    gap["difference"],
                )
            else:
                print(" ", sign, "·", kind, "· расхождение за пределами выведенного ряда")
            if kind in ("algebraic", "quadrature"):
                scale = branch["evidence"]["metric_scale_power"]
                if scale not in seen:
                    print("   Ω^(D−2) =", scale)
                    seen.add(scale)
    for case in report["skipped"]:
        print("Пропущено", case["labels"], case["reason"])


def main(argv):
    parser = argparse.ArgumentParser(
        prog="physics_cas frames",
        description="Сравнить действия при замене скалярного поля и конформном преобразовании метрики",
    )
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("model", nargs="?", type=Path)
    src.add_argument(
        "--compare",
        type=Path,
        metavar="FILE",
        help="Проверить совпавшие профили compare из TOML или JSON",
    )
    src.add_argument("--replay", type=Path, metavar="FILE.json")
    parser.add_argument(
        "--order", type=int, help="Сколько степеней показывать в диагностическом ряде"
    )
    parser.add_argument("--json", type=Path, metavar="FILE.json")
    parser.add_argument("--series", action="store_true", help="Вывести оба канонических ряда")
    parser.add_argument("--emit", type=Path, metavar="FILE.lean")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.replay and (args.json or args.order is not None):
        parser.error("Нельзя изменять вход при воспроизведении")
    for dest, suffix in ((args.json, ".json"), (args.emit, ".lean")):
        if dest and (
            dest.suffix != suffix
            or dest.resolve() == (args.replay or args.model or args.compare).resolve()
        ):
            parser.error("Проверьте выходной файл " + suffix)
    try:
        if args.replay:
            run = replay(args.replay)
            print("REPRODUCED")
        else:
            if args.compare:
                if args.compare.suffix == ".json":
                    original = compare.replay(args.compare).report["input"]
                else:
                    original = compare.load(args.compare)
                data = {"comparison": original}
            else:
                data = tomllib.loads(args.model.read_text(encoding="utf-8"))
            if args.order is not None:
                data["order"] = args.order
            run = experiment(data)
        summary(run, args.series)
        if args.json:
            write_file(args.json, encode(run.report))
        if args.verify or args.emit:
            source = run.certificate()
            if args.verify:
                from .frame_lean import THEOREM
                from .lean import verify

                print(
                    "LEAN_VERIFIED · Алгебраические условия ·",
                    ", ".join(verify(source, theorem=THEOREM)),
                )
            if args.emit:
                write_file(args.emit, source)
        return 0 if args.replay or run.report["status"] not in ("NO_PAIRS", "INCOMPLETE") else 2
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
