"""Minimum-cost experiments distinguishing independently refitted model families."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

import sympy as sp

from . import joint
from .bands import unit
from .contrast import Limit
from .discrimination import Budget, compare, corners
from .expressions import Expressions, symbols
from .joint_models import prepare
from .measure_models import number
from .polytope import Signal


def responses(config, model, scenes, probes):
    """Exact static channels affine in the unknowns, with arbitrary rational known inputs."""
    outputs = model.get("response")
    if set(model) != {"response"} or not isinstance(outputs, dict):
        raise ValueError("Для каждой модели нужна таблица response")
    symbols(list(outputs))
    names = config.names
    params = symbols(list(names))
    time = sp.Symbol("t")
    result = {}
    used = set()
    for p in probes.values():
        scene = scenes[p.scene]
        if not isinstance(scene, dict) or p.channel not in outputs:
            raise ValueError("Проверьте опыт и канал response")
        known = symbols(sorted(scene))
        env = Expressions((*params, time, *known))
        expr = env.parse(outputs[p.channel])
        fixed = {time: p.at} | {s: number(scene[str(s)]) for s in known}
        for g in env.nonzero:
            guard = g.xreplace(fixed)
            if guard.free_symbols or guard == 0 or not guard.is_finite:
                raise ValueError("В response нужны известные ненулевые знаменатели")
        f = sp.expand(expr.xreplace(fixed))
        c = f.xreplace(dict.fromkeys(params, sp.S.Zero))
        row = tuple(f.diff(s) for s in params)
        if not all(v.is_Rational for v in (*row, c)):
            raise ValueError("Для response нужна аффинная зависимость от параметров")
        used.update(str(s) for s in f.free_symbols)
        result[p.name] = Signal(
            c, row + tuple(sp.Integer(p.group == g) for g in config.groups), sp.S.Zero
        )
    if set(names) != used:
        raise ValueError("Неиспользуемый параметр response")
    return result


@dataclass
class Family:
    report: dict
    outer: list
    inner: list
    failure: bool


def fit(data, settings, model, scenes, probes, biases, observed, step, order, future):
    if not isinstance(model, dict):
        raise TypeError("Нужна таблица модели")
    bounds = model.get("bounds", {})
    law = {k: v for k, v in model.items() if k != "bounds"}
    cfg = joint.parse(settings | {"bounds": bounds}, probes, observed, biases, family=True)
    if data["kind"] == "response":
        signals = responses(cfg, law, scenes, probes)
        cells, counts = joint.contract(
            cfg,
            signals,
            probes,
            biases,
            observed,
            step,
            order,
            evaluate=lambda values, *args: values,
        )
    else:
        setups = prepare(data, law, scenes, probes, cfg.names)
        cells, counts = joint.contract(cfg, setups, probes, biases, observed, step, order)
    dim = len(cfg.names) + len(cfg.groups)
    report = {
        "coordinates": [*cfg.names, *("bias." + k for k in cfg.groups)],
        "search": counts,
        "cells": [v.describe() for v in cells],
        "projections": {k: joint.projection(cells, unit(dim, i)) for i, k in enumerate(cfg.names)},
        "predictions": joint.predict([(c, c.outer) for c in cells], probes, observed),
    }
    return Family(
        report,
        corners(cells, future, False),
        corners(cells, future, True),
        any(c.reason for c in cells),
    )


def cheapest(costs, cuts):
    """Exact weighted hitting set on the accumulated counterexamples."""
    requirements = tuple(
        sorted({tuple(c["must_include_one_of"]) for c in cuts}, key=lambda r: (len(r), r))
    )
    if requirements and not requirements[0]:
        return None

    @cache
    def choose(remaining):
        if not remaining:
            return 0, 0, ()

        def add(k):
            cost, n, tail = choose(tuple(row for row in remaining if k not in row))
            return costs[k] + cost, n + 1, tuple(sorted((k, *tail)))

        return min(map(add, remaining[0]))

    cost, _, names = choose(requirements)
    return {"cost": cost, "probes": list(names)}


def separate(pairs, families, future, selected, budget):
    sections = []
    for i, j in pairs:
        hit, rules = compare(
            families[i].outer, families[j].outer, future, selected, False, budget, explain=True
        )
        if hit:
            return {"models": [i, j], **hit}, []
        lower = min((Q(r["error_scale"]) for r in rules if r["error_scale"] != "oo"), default=None)
        sections.append(
            {
                "models": [i, j],
                "rules": rules,
                "separates_below": str(lower) if lower is not None else "oo",
            }
        )
    return None, sections


def optimize(pairs, families, future, budget, inner, cuts):
    """Each collision supplies a necessary clause. Outer cuts are local to the cover."""
    costs = {p.name: p.cost for p in future}
    while (candidate := cheapest(costs, cuts)) is not None:
        selected = set(candidate["probes"])
        if inner:
            for i, j in pairs:
                hit, _ = compare(
                    families[i].inner, families[j].inner, future, selected, True, budget
                )
                if hit:
                    cuts.append({"models": [i, j], **hit})
                    break
            else:
                return candidate, []
        else:
            hit, sections = separate(pairs, families, future, selected, budget)
            if not hit:
                return candidate, sections
            cuts.append(hit)
    return None, []


def collisions(pairs, families, future, selected, budget):
    """Upper limits for continued discrimination when future errors increase."""
    out = {}
    for i, j in pairs:
        hit, _ = compare(
            families[i].inner, families[j].inner, future, selected, True, budget, closest=True
        )
        if hit:
            out[i, j] = hit
    return out


def attach(sections, hits):
    for section in sections:
        if hit := hits.get(tuple(section["models"])):
            if Q(hit["error_scale"]) < Q(section["separates_below"]):
                raise ArithmeticError("Несогласованные пороги ошибок")
            section["overlap_from"] = hit


def contenders(future, cost, cuts):
    """All equal-cost sets not already ruled out by nominal inner witnesses."""
    costs = {p.name: p.cost for p in future}
    required = [set(c["must_include_one_of"]) for c in cuts]
    for n in range(1, len(future) + 1):
        if sum(sorted(costs.values())[:n]) > cost:
            break
        for picked in combinations(costs, n):
            if sum(costs[k] for k in picked) == cost and all(
                s.intersection(picked) for s in required
            ):
                yield picked


def robust_choice(report, pairs, families, future, budget, first):
    """Rank the tied plans. Certify a strict winner only against real collisions."""
    cost = report["plan"]["cost"]
    chosen = tuple(report["plan"]["probes"])
    lower = min(Q(p["separates_below"]) for p in report["pairs"])
    history = {}
    for trial in contenders(future, cost, report["counterexamples"]):
        selected = set(trial)
        if trial == chosen:
            hits = first
        else:
            hits = collisions(pairs, families, future, selected, budget)
        pair, hit = min(hits.items(), key=lambda v: Q(v[1]["error_scale"]))
        history[trial] = {"probes": list(trial), "models": list(pair), **hit}
        if trial == chosen or Q(hit["error_scale"]) <= lower:
            continue
        clash, sections = separate(pairs, families, future, selected, budget)
        if clash:
            continue
        attach(sections, hits)
        score = min(Q(p["separates_below"]) for p in sections)
        if score > lower:
            lower = score
            report.update(plan={"cost": cost, "probes": list(trial)}, pairs=sections)
    del history[tuple(report["plan"]["probes"])]
    upper = max((Q(h["error_scale"]) for h in history.values()), default=Q(1))
    result = {
        "separates_below": str(lower),
        "other_plans_overlap_from": str(upper),
        "challengers": list(history.values()),
        "strict_winner": upper < lower,
    }
    if upper < lower:
        # A short rational scale at which this plan alone suffices at its cost.
        den = 1
        while (scale := Q(int(upper * den) + 1, den)) >= lower:
            den *= 10
        result["unique_at"] = str(scale)
    report["robustness"] = result


def solve(spec, data, models, scenes, probes, biases, observed, step, order):
    if (
        not isinstance(spec, dict)
        or set(spec) - {"depth", "budget", "max_games", "robust"}
        or len(models) < 2
    ):
        raise ValueError("Для families нужны минимум две модели и настройки поиска")
    limit = spec.get("max_games", 4096)
    if type(limit) is not int or not 1 <= limit <= 50000:
        raise ValueError("max_games должен быть целым числом от 1 до 50000")
    budget = Budget(limit)
    settings = {k: v for k, v in spec.items() if k in {"depth", "budget"}}
    future = tuple(p for k, p in probes.items() if k not in observed)
    robust = spec.get("robust", False)
    if type(robust) is not bool or (robust and any(p.error <= 0 for p in future)):
        raise ValueError(
            "robust — логический флаг, при включении нужны положительные ошибки будущих проб"
        )
    families = {
        name: fit(data, settings, m, scenes, probes, biases, observed, step, order, future)
        for name, m in models
    }
    survivors = [k for k, v in families.items() if v.report["cells"]]
    confirmed = [k for k, v in families.items() if v.inner]
    report = {
        "families": {k: v.report for k, v in families.items()},
        "survivors": survivors,
        "confirmed_compatible": confirmed,
        "status": "UNRESOLVED",
        "plan": None,
        "optimal_cost": False,
        "cost_floor": None,
        "counterexamples": [],
        "pairs": [],
    }
    if len(survivors) < 2:
        if not survivors:
            report["status"] = "REJECTED"
        elif confirmed:
            report["status"] = "RETAINED"
        return report
    pairs = list(combinations(survivors, 2))
    cuts = report["counterexamples"]
    try:
        necessary, _ = optimize(pairs, families, future, budget, True, cuts)
        if necessary is None:
            report.update(status="OVERLAP", common_outcome=cuts[-1])
            return report
        report["cost_floor"] = necessary["cost"]
        if any(families[k].failure for k in survivors):
            report["reason"] = "Для части ячеек не подтверждено решение ОДУ"
            return report
        conservative = list(cuts)
        plan, sections = optimize(pairs, families, future, budget, False, conservative)
        if not plan:
            report["reason"] = "Внешние области пересекаются, совместимость не подтверждена"
            return report
        report.update(
            status="PLANNED",
            plan=plan,
            optimal_cost=plan["cost"] == necessary["cost"],
            pairs=sections,
        )
        # Thresholds apply only to the independent errors of the chosen future
        # readings. The old measurements and calibration bounds stay fixed.
        selected = set(plan["probes"])
        if all(probes[k].error > 0 for k in selected):
            hits = collisions(pairs, families, future, selected, budget)
            attach(sections, hits)
            if robust and report["optimal_cost"] and hits:
                robust_choice(report, pairs, families, future, budget, hits)
            elif robust:
                report["reason"] = (
                    "Для сравнения запаса точности нужны доказанный минимум стоимости и внутренняя пара"
                )
    except Limit as exc:
        report["reason"] = str(exc)
    finally:
        report["solver"] = {"games": budget.games, "columns": budget.columns}
    return report


def summary(r, show):
    from .measure import decimal

    def approx(value, upper=False):
        return decimal(sp.Rational(value), upper=upper) if value != "oo" else "∞"

    print("Не исключены ·", ", ".join(r["survivors"]) or "нет")
    print("Совместимость подтверждена ·", ", ".join(r["confirmed_compatible"]) or "нет")
    if reason := r.get("reason"):
        print(reason)
    if p := r["plan"]:
        print(
            "Измерить ·",
            ", ".join(p["probes"]),
            "· стоимость",
            p["cost"],
            "· нижняя граница",
            r["cost_floor"],
        )
    if robust := r.get("robustness"):
        if scale := robust.get("unique_at"):
            print("Единственный план при этой стоимости после умножения погрешностей на", scale)
        else:
            print("Строгое преимущество по запасу точности не подтверждено")
    for pair in r["pairs"]:
        print(*pair["models"], "· разделение · комбинаций", len(pair["rules"]))
        if show:
            print("  Разделимы при множителе ошибок меньше", approx(pair["separates_below"]))
            if hit := pair.get("overlap_from"):
                print("  Общий исход при множителе от", approx(hit["error_scale"], True))
            for rule in pair["rules"][:5]:
                print("  Веса ·", rule["weights"], "· запас ≥", approx(rule["gap"]))
            if len(pair["rules"]) > 5:
                print("  Остальные комбинации доступны в JSON")
    if hit := r.get("common_outcome"):
        print(*hit["models"], "· существует общий исход")
        if show:
            for k, v in hit["readings"].items():
                print(" ", k, "·", approx(v), "…", approx(v, True))
    if show and "solver" in r:
        print("Поиск ·", r["solver"])
