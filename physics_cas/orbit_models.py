"""Polynomial observables and their compilation from a common source and test-body law."""

from dataclasses import dataclass, field, replace
from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from . import coherence_models
from .calibrate_models import compile_modes, ratio
from .expressions import Expressions, symbols


def check(ok, msg="Проверьте задачу orbit"):
    if not ok:
        raise ValueError(msg)


@dataclass(frozen=True)
class Problem:
    variables: tuple
    observations: tuple
    probes: tuple
    targets: tuple
    costs: dict
    budget: int
    functions: dict
    sources: dict
    drivers: dict
    charges: dict
    table: coherence_models.Problem | None
    shifts: dict = field(default_factory=dict)
    combinations: dict = field(default_factory=dict)

    def plans(self):
        for size in range(len(self.probes) + 1):
            for keys in combinations(self.probes, size):
                cost = sum(self.costs[k] for k in keys)
                if cost <= self.budget:
                    yield {"add": list(keys), "cost": cost}


def coupled(raw, release=None):
    check(
        isinstance(raw, dict)
        and {"table", "sources"} <= raw.keys() <= {"table", "sources", "modes"}
    )
    table = coherence_models.parse(raw["table"])
    check(not raw["table"].get("tested"))
    readings = table.observations | table.probes | table.targets
    sources = raw["sources"]
    check(
        isinstance(sources, dict)
        and set(sources) == {r.source for r in readings.values()}
        and 2 <= len(sources) <= 6,
        "Нужно от двух до шести источников с заданными зарядами",
    )
    n = len(table.channels)
    basis = {k: tuple(map(Q, r.band.row)) for k, r in readings.items()}
    drivers, rows = compile_modes(raw.get("modes", {}), table.channels, basis)
    charges = {}
    for key, spec in sorted(sources.items()):
        check(isinstance(spec, dict) and {"charge"} <= spec.keys() <= {"charge", "effect"})
        a, h = spec["charge"], spec.get("effect", {})
        check(
            isinstance(a, dict)
            and set(a) == set(table.channels)
            and isinstance(h, dict)
            and h.keys() <= drivers.keys()
        )
        charges[key] = tuple(ratio(a[c]) for c in table.channels) + tuple(
            ratio(h.get(c, "0")) for c in drivers
        )
    shifts = {}
    if release is not None:
        from .orbit_release import compile_shifts

        table, shifts = compile_shifts(release, table, drivers, rows, charges)
        readings = table.observations | table.probes | table.targets
    names = [*table.channels, "universal", *drivers]
    variables = symbols(names)
    check(len(variables) <= 10)
    d = sp.Matrix(variables[:n])
    x = d.col_join(
        sp.Matrix(
            len(drivers),
            1,
            [t * d.dot(v) for t, v in zip(variables[n + 1 :], drivers.values(), strict=True)],
        )
    )
    check(len(set(charges.values())) >= 2, "Для сравнения нужны различные функции заряда")
    beta = {s: variables[n] + x.dot(v) for s, v in charges.items()}
    functions = {k: beta[r.source] * x.dot(rows[k]) for k, r in readings.items()}

    def lift(group):
        return {
            k: replace(r, band=replace(r.band, row=tuple(map(sp.Rational, rows[k]))))
            for k, r in group.items()
        }

    lifted = replace(
        table,
        channels=(*table.channels, *drivers),
        observations=lift(table.observations),
        probes=lift(table.probes),
        targets=lift(table.targets),
    )
    return Problem(
        variables,
        tuple(table.observations),
        tuple(table.probes),
        tuple(table.targets),
        table.costs,
        table.budget,
        functions,
        beta,
        drivers,
        charges,
        lifted,
        shifts,
    )


def parse(spec):
    check(isinstance(spec, dict))
    if "coupled" in spec:
        check(
            spec.keys() <= {"coupled", "seed", "exact", "bands", "repeat", "tested", "release"}
            and ("release" not in spec or isinstance(spec["release"], dict))
            and not {"bands", "exact"} <= spec.keys()
            and ("tested" not in spec or "exact" in spec or "bands" in spec)
            and ("repeat" not in spec or "bands" in spec)
            and all(isinstance(spec[k], dict) for k in ("bands", "repeat", "tested") if k in spec)
        )
        p = coupled(spec["coupled"], spec.get("release"))
        if p.shifts:
            from .orbit_release import discover

            data = spec.get("bands", spec.get("exact", {}))
            check(isinstance(data, dict) and data.keys() <= set(p.observations + p.probes))
            return discover(p, sorted(set(p.observations) | data.keys()))
        return p
    check(
        {"variables", "observations", "targets"}
        <= spec.keys()
        <= {"variables", "observations", "targets", "probes", "costs", "budget"}
    )
    variables = symbols(spec["variables"])
    check(1 <= len(variables) <= 10)
    env = Expressions(variables)
    functions = {}

    def group(key, lo, hi):
        raw = spec.get(key, {})
        check(isinstance(raw, dict) and lo <= len(raw) <= hi)
        symbols(list(raw))
        for k, v in sorted(raw.items()):
            check(k not in functions)
            f = env.parse(v)
            check(not env.nonzero, "Ожидался полином без переменных в знаменателях")
            poly = sp.Poly(f, *variables, domain=sp.QQ)
            check(poly.total_degree() <= 8 and len(poly.terms()) <= 256)
            functions[k] = poly.as_expr()
        return tuple(sorted(raw))

    obs = group("observations", 1, 24)
    probes = group("probes", 0, 10)
    targets = group("targets", 1, 8)
    costs = spec.get("costs", {})
    check(isinstance(costs, dict) and costs.keys() <= set(probes))
    costs = {k: costs.get(k, 1) for k in probes}
    check(all(type(v) is int and 1 <= v <= 10000 for v in costs.values()))
    budget = spec.get("budget", sum(costs.values()))
    check(type(budget) is int and 0 <= budget <= 100000)
    return Problem(variables, obs, probes, targets, costs, budget, functions, {}, {}, {}, None)


def from_calibrate(parent, cfg):
    from .calibrate import FORMAT

    check(parent["format"] == FORMAT and parent["status"] == "forecast")
    spec = parent["input"]
    check(not spec.get("bounds"), "Границы на отклик нельзя переносить как границы на связи")
    check(
        isinstance(cfg, dict)
        and {"sources"}
        <= cfg.keys()
        <= {"sources", "observations", "probes", "budget", "effects", "seed"}
    )
    table = spec["table"].copy()
    extra = set()
    for name in ("observations", "probes"):
        rows = cfg.get(name, {})
        check(isinstance(rows, dict) and not rows.keys() & table.get(name, {}).keys())
        table[name] = table.get(name, {}) | rows
        extra.update(rows)
    if "budget" in cfg:
        table["budget"] = cfg["budget"]
    effects = cfg.get("effects", {})
    modes = spec.get("modes", {}).copy()
    check(isinstance(effects, dict) and effects.keys() <= modes.keys())
    for k, h in effects.items():
        check(isinstance(h, dict) and h.keys() <= extra)
        modes[k] = modes[k] | {"effect": modes[k]["effect"] | h}
    out = {"coupled": {"table": table, "modes": modes, "sources": cfg["sources"]}}
    if "seed" in cfg:
        out["seed"] = cfg["seed"]
    return out
