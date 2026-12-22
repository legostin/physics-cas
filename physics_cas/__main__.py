"""Command line entry point for symbolic exploration and proof replay."""

import argparse
import json
import sys
from dataclasses import replace
from pathlib import Path

import sympy as sp

from .discover import discover, momentum_map
from .family import analyze, independent_indices, parameter_shifts
from .lean import POISSON_THEOREM, generate, verify
from .model import axes, read_model
from .poisson import analyze_poisson
from .poisson import report as poisson_report
from .poisson_lean import certificate


def formula(expr):
    return str(expr).replace("**", "^")


def show_poisson(algebra):
    print(
        f"Скобки Пуассона · {{px, py}} = {formula(algebra.field)}"
        if algebra.field
        else "Канонические скобки Пуассона"
    )
    if algebra.nonzero:
        print(
            "Условия для коэффициентов · " + ", ".join(f"{formula(p)} ≠ 0" for p in algebra.nonzero)
        )
    if algebra.hamiltonian is not None:
        print("H =", formula(algebra.hamiltonian), "· коммутирует с интегралами")
    else:
        print("Гамильтониан не найден в линейной оболочке базиса.")
    for name, expr in algebra.relations.items():
        print(f"{name} = {formula(expr)}")
    print(
        "Генераторы при фиксированном H ·" if algebra.hamiltonian is not None else "Генераторы ·",
        ", ".join(map(str, algebra.generators)) or "нет дополнительных",
    )
    for (i, j), expr in algebra.brackets.items():
        print(f"{{{i}, {j}}} = {formula(expr)}")
    for (i, j), expr in algebra.unreduced.items():
        print(f"UNRESOLVED · {{{i}, {j}}} = {formula(expr)} в скоростях")
    print(
        "Замыкание · "
        + {
            "abelian": "коммутативное",
            "linear": "линейное",
            "quadratic": "квадратичное",
            "affine": "с центральным слагаемым",
            "unresolved": "не установлено",
        }[algebra.closure]
    )
    if algebra.cyclic:
        data = algebra.cyclic
        print("Циклический базис · " + ", ".join(map(formula, data["basis"])))
        print("Диагональ формы Киллинга · " + ", ".join(map(formula, data["killing_diagonal"])))
        value = data["casimir_value"]
        print(
            "Казимир · "
            + formula(data["casimir"])
            + (f" = {formula(value)}" if value is not None else "")
        )
        for condition, kind in data["real_forms"].items():
            print(f"{condition}  →  {kind}")


def describe_case(model, result, condition, path, args):
    independent = independent_indices(model, result)
    record = {
        "condition": condition,
        "force": [str(f) for _, _, f in axes(model.force)],
        "monomials": result.monomials,
        "matrix_rank": result.monomials - result.nullity,
        "nullity": result.nullity,
        "functional_rank": len(independent),
        "independent": [i + 1 for i in independent],
        "invariants": [],
        "status": "NOT_FOUND",
    }
    print(
        f"Степень ≤ {result.degree} · мономов {result.monomials} · размерность ядра {result.nullity}"
    )
    if not result.invariants:
        print("NOT_FOUND · Непостоянных полиномиальных интегралов в этом классе не найдено.")
        return record
    basis = result.momentum_basis or result.invariants
    for i, (expr, physical) in enumerate(zip(basis, result.invariants), 1):
        label = formula(expr)
        if i > 1 and expr == basis[0] ** i:
            label = f"I1^{i}"
        dim = str(model.dimension_of(physical))
        print(f"I{i} = {label}    [I{i}] = {dim}")
        record["invariants"].append(
            {
                "expression": str(expr),
                "in_velocities": str(physical),
                "dimension": dim,
            }
        )
    print(
        "Функционально независимы при общих значениях "
        + ", ".join(f"I{i + 1}" for i in independent)
    )
    print("SYMBOLIC · Для каждого элемента базиса m·dI/dt = 0.", flush=True)
    record["status"] = "SYMBOLIC"
    algebra = None
    if args.poisson:
        algebra = analyze_poisson(model, result)
        record["poisson"] = poisson_report(algebra)
        show_poisson(algebra)
    if not (path or args.verify or args.portrait):
        return record
    source = generate(model, result.invariants)
    extra = certificate(model, result, algebra) if algebra else ""
    source += extra
    if path:
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(source, encoding="utf-8")
        print(f"Lean: {path}")
        record["proof_file"] = str(path)
    axioms = verify(source) if args.verify else None
    if axioms is not None:
        print("VERIFIED · Lean · Generated.conservation · " + ", ".join(axioms), flush=True)
        record.update(status="VERIFIED", axioms=axioms)
        if extra:
            print(
                f"VERIFIED · Lean · {POISSON_THEOREM} · классификация алгебры остаётся символьной"
            )
            record["poisson"]["identities_status"] = "VERIFIED"
    if args.portrait:
        from .portrait import portrait

        page = portrait(model, result.invariants[0], source, axioms)
        args.portrait.parent.mkdir(exist_ok=True, parents=True)
        args.portrait.write_text(page, encoding="utf-8")
        print(f"Фазовый портрет: {args.portrait}")
    return record


def run(model, args):
    print("m > 0")
    if model.inverse_radius:
        print("rho = 1/√(x² + y²) · r > 0")
    for q, u, component in axes(model.force):
        print(f"m·d{u}/dt =", formula(component), f"   d{q}/dt = {u}")
    for name, dim in model.parameters.items():
        print(f"[{name}] = {dim}")
    shifts = parameter_shifts(model)
    for shift in shifts:
        print("Сила не меняется при сдвиге " + ", ".join(f"Δ{p} = {c}·ε" for p, c in shift.items()))
    if args.momenta:
        for symbol, expr in momentum_map(model).items():
            print(f"{symbol} = {expr}")
    report = {
        "format": "physics-cas/1",
        "model": str(args.model),
        "sympy": sp.__version__,
        "state": list(map(str, model.state)),
        "degree": model.degree,
        "momenta": args.momenta,
        "inverse_radius": model.inverse_radius,
        "parameters": {str(p): str(d) for p, d in model.parameters.items()},
        "force_preserving_shifts": [{str(p): str(c) for p, c in shift.items()} for shift in shifts],
    }
    if not args.vary:
        result = discover(model, momenta=args.momenta)
        report["cases"] = [describe_case(model, result, None, args.emit, args)]
        return report

    family = analyze(model, args.vary, momenta=args.momenta)
    report["family"] = {
        "parameter": args.vary,
        "minor": str(family.minor),
        "rows_zero_based": list(family.rows),
        "columns_zero_based": list(family.columns),
        "rejected_values": list(map(str, family.rejected)),
        "unresolved_factors": list(map(str, family.unresolved)),
    }
    print(f"Поиск по {args.vary} · остальные коэффициенты общие · минор порядка {len(family.rows)}")
    if family.rejected:
        print(
            "Размерность ядра не выросла при "
            + ", ".join(f"{args.vary} = {formula(v)}" for v in family.rejected)
        )
    for factor in family.unresolved:
        print(f"UNRESOLVED · Осталось проверить {formula(factor)} = 0")
    if not family.branches and not family.unresolved:
        print("Для этой степени при общих остальных коэффициентах скачков размерности ядра нет.")
    print("\nОбщий случай")
    report["cases"] = [describe_case(model, family.generic, None, args.emit, args)]
    for index, branch in enumerate(family.branches, 1):
        condition = {args.vary: str(branch.value)}
        print(f"\nВетвь {index} · {args.vary} = {formula(branch.value)}")
        path = args.emit
        if path:
            path = path.with_name(f"{path.stem}_case{index}.lean")
        report["cases"].append(describe_case(branch.model, branch.result, condition, path, args))
    print(
        "\nУсловия ветвления и ранги вычисляет SymPy. Проверка Lean относится к сохранению выражений."
        if args.verify
        else "\nСимвольный расчёт в SymPy. Lean не запускался."
    )
    return report


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "passive":
        from .passive import main as passive_main

        return passive_main(argv[1:])
    if argv and argv[0] == "feedback":
        from .feedback import main as feedback_main

        return feedback_main(argv[1:])
    if argv and argv[0] == "transport":
        from .transport import main as transport_main

        return transport_main(argv[1:])
    if argv and argv[0] == "profile":
        from .profile import main as profile_main

        return profile_main(argv[1:])
    if argv and argv[0] == "resolve":
        from .resolve import main as resolve_main

        return resolve_main(argv[1:])
    if argv and argv[0] == "repair":
        from .repair import main as repair_main

        return repair_main(argv[1:])
    if argv and argv[0] == "bridge":
        from .bridge import main as bridge_main

        return bridge_main(argv[1:])
    if argv and argv[0] == "universal":
        from .universal import main as universal_main

        return universal_main(argv[1:])
    if argv and argv[0] == "scaling":
        from .scaling import main as scaling_main

        return scaling_main(argv[1:])
    if argv and argv[0] == "exchange":
        from .exchange import main as exchange_main

        return exchange_main(argv[1:])
    if argv and argv[0] == "measure":
        from .measure import main as measure_main

        return measure_main(argv[1:])
    if argv and argv[0] == "radial":
        from .radial import main as radial_main

        return radial_main(argv[1:])
    if argv and argv[0] == "frames":
        from .frames import main as frames_main

        return frames_main(argv[1:])
    if argv and argv[0] == "compare":
        from .compare import main as compare_main

        return compare_main(argv[1:])
    if argv and argv[0] == "curved":
        from .curved import main as curved_main

        return curved_main(argv[1:])
    if argv and argv[0] == "field":
        from .field import main as field_main

        return field_main(argv[1:])
    if argv and argv[0] == "synth":
        from .synth import main as synth_main

        return synth_main(argv[1:])
    if argv and argv[0] == "lab":
        from .lab import main as lab_main

        return lab_main(argv[1:])
    parser = argparse.ArgumentParser(
        description="Поиск первых интегралов на прямой и на плоскости",
        epilog="Для моделей, синтеза, полей и сравнения теорий вызовите python -m physics_cas с командой lab, synth, field, curved, compare, frames, radial, measure или exchange и флагом --help",
    )
    parser.add_argument("model", type=Path, help="Модель в TOML")
    parser.add_argument(
        "--poisson", action="store_true", help="Найти алгебру скобок Пуассона, включает --momenta"
    )
    parser.add_argument(
        "--momenta", action="store_true", help="Искать полиномы по координатам и импульсам p = m·v"
    )
    parser.add_argument(
        "--degree", type=int, choices=range(1, 9), help="Переопределить степень поиска"
    )
    parser.add_argument(
        "--vary", metavar="NAME", help="Найти значения одного коэффициента, при которых растёт ядро"
    )
    parser.add_argument(
        "--json", type=Path, metavar="FILE.json", help="Записать отчёт об исследовании"
    )
    parser.add_argument(
        "--verify", action="store_true", help="Проверить все найденные базисы в Lean"
    )
    parser.add_argument(
        "--emit",
        type=Path,
        metavar="FILE.lean",
        help="Сохранить теорему и отдельные файлы для особых случаев",
    )
    parser.add_argument(
        "--portrait", type=Path, metavar="FILE.html", help="Фазовый портрет Даффинга"
    )
    args = parser.parse_args(argv)
    args.momenta = args.momenta or args.poisson
    try:
        if args.emit and args.emit.suffix != ".lean":
            parser.error("--emit ожидает путь .lean")
        if args.portrait and args.portrait.suffix != ".html":
            parser.error("--portrait ожидает путь .html")
        if args.json and args.json.suffix != ".json":
            parser.error("--json ожидает путь .json")
        if args.vary is not None and (not args.vary or args.portrait):
            parser.error("--vary требует имя коэффициента и несовместим с --portrait")
        if args.poisson and args.portrait:
            parser.error("--poisson несовместим с --portrait")
        model = read_model(args.model)
        if args.degree is not None:
            model = replace(model, degree=args.degree)
        report = run(model, args)
        if args.json:
            args.json.parent.mkdir(exist_ok=True, parents=True)
            args.json.write_text(
                json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
            )
            print(f"Отчёт: {args.json}")
        if report.get("family", {}).get("unresolved_factors") or any(
            case.get("poisson", {}).get("unresolved") for case in report["cases"]
        ):
            return 3
        return 0 if any(case["nullity"] for case in report["cases"]) else 2
    except (OSError, ValueError, ArithmeticError, RuntimeError) as exc:
        print(f"Ошибка: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
