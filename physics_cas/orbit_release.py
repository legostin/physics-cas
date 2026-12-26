"""Source coefficient intervals and induced products with requested responses."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

import sympy as sp

from .calibrate_models import ratio
from .coherence_models import bounds
from .contrast import dot
from .expressions import symbols
from .orbit_laws import compact
from .orbit_models import check


@dataclass(frozen=True)
class Shift:
    center: Q
    radius: Q
    products: dict

    def value(self, t):
        return self.center + self.radius * t


def compile_shifts(spec, table, drivers, rows, charges):
    """Append standardized modes after the ordinary ones. Inputs are local copies."""
    check(isinstance(spec, dict) and spec and len(drivers) + len(spec) <= 6)
    symbols(list(spec))
    check(not spec.keys() & drivers.keys())
    targets = table.targets.copy()
    scales = table.scales.copy()
    result = {}
    n = len(table.channels)
    for name, cfg in sorted(spec.items()):
        check(isinstance(cfg, dict) and cfg.keys() == {"driver", "sources", "range"})
        raw, pattern = cfg["driver"], cfg["sources"]
        check(isinstance(raw, dict) and raw.keys() <= set(table.channels))
        check(isinstance(pattern, dict) and pattern.keys() <= charges.keys())
        driver = tuple(ratio(raw.get(k, "0")) for k in table.channels)
        weights = {k: ratio(pattern.get(k, "0")) for k in charges}
        lo, hi = map(Q, bounds(cfg["range"]))
        check(
            lo < hi and any(driver) and any(weights.values()), "Нужен ненулевой эффект и диапазон"
        )
        center, radius = (lo + hi) / 2, (hi - lo) / 2
        drivers[name] = driver
        for k, w in weights.items():
            v = charges[k]
            base = tuple(x + w * center * y for x, y in zip(v[:n], driver, strict=True))
            charges[k] = base + v[n:] + (w * radius,)
        for k in rows:
            rows[k] += (Q(0),)
        # If the target is proportional to the driver, its product with the
        # physical (not standardized) shift is another *linear* lifted row.
        pivot = next(i for i, x in enumerate(driver) if x)
        products = {}
        for k, r in table.targets.items():
            a = rows[k]
            c = a[pivot] / driver[pivot]
            if not c or any(a[n:]) or a[:n] != tuple(c * x for x in driver):
                continue
            key = k + "@" + name
            products[k] = key
            targets[key] = replace(r, name=key)
            rows[key] = tuple(center * x for x in a[:-1]) + (radius * c,)
            scales[key] = table.scales[k]
        result[name] = Shift(center, radius, products)
    return replace(table, targets=targets, scales=scales), result


def sensed(p, keys):
    group = p.table.observations | p.table.probes
    return sorted({group[k].source for k in keys})


def kernel(p, rows, keys):
    first, *others = (p.charges[k] for k in sensed(p, keys))
    matrix = [rows[k] for k in keys]
    matrix.extend(tuple(a - b for a, b in zip(row, first, strict=True)) for row in others)
    return sp.Matrix(matrix).nullspace()


def discover(p, keys):
    """Find combinations of source offsets fixed by every lifted translation.
    This is a candidate generator. Actual identifiability is checked separately.
    """
    t = p.table
    rows = {k: v.band.row for k, v in (t.observations | t.probes).items()}
    blind = kernel(p, rows, keys)
    n = len(t.channels) - len(p.drivers)
    effects = {}
    for name, s in p.shifts.items():
        row = [s.center * x for x in p.drivers[name]] + [Q(0)] * len(p.drivers)
        row[t.channels.index(name)] = s.radius
        effects[name] = tuple(row)
    matrix = sp.Matrix(
        len(blind), len(effects), [dot(r, h) for h in blind for r in effects.values()]
    )
    # Every mode contributes an independent column in the lifted space.
    targets = t.targets.copy()
    functions = p.functions.copy()
    scales = t.scales.copy()
    combinations = {}
    d = p.variables[:n]
    modes = tuple(
        z * dot(v, d) for v, z in zip(p.drivers.values(), p.variables[n + 1 :], strict=True)
    )
    active = sensed(p, keys)
    by_source = {r.source: r for r in t.targets.values() if r.source in active}
    for v in matrix.nullspace():
        w = compact(dict(zip(effects, v, strict=True)))
        row = tuple(sp.Rational(dot(v, col)) for col in zip(*effects.values(), strict=True))
        for source, r in by_source.items():
            if len(w) == 1:
                s = p.shifts[next(iter(w))]
                if any(t.targets[k].source == source for k in s.products):
                    continue
            # A later reading can change the basis. Keep names tied to the weights.
            label = "+".join(j if c == "1" else f"{c}*{j}" for j, c in w.items())
            k = f"{source}#{label}"
            combinations[k] = {"source": source, "weights": w}
            targets[k] = replace(r, name=k, band=replace(r.band, row=row))
            scales[k] = Q(1)
            functions[k] = p.sources[source] * dot(row, d + modes)
    return replace(
        p,
        table=replace(t, targets=targets, scales=scales),
        functions=functions,
        targets=tuple(targets),
        combinations=combinations,
    )


def directions(p, keys, proof):
    """Translate in (d,z), correcting g to preserve each measured source.

    In the original variables a translated mode is a rational function,
    and it exists only on the portions satisfying the driver cone.
    """
    readings = p.table.observations | p.table.probes | p.table.targets
    rows = {k: tuple(map(Q, r.band.row)) for k, r in readings.items()}
    active = sensed(p, keys)
    first = p.charges[active[0]]
    n = len(p.table.channels) - len(p.drivers)
    result = []
    for v in kernel(p, rows, keys):
        step = tuple(map(Q, v))
        lead = next((dot(rows[k], step) for k in p.targets if dot(rows[k], step)), Q(1))
        h = tuple(x / lead for x in step)
        g = -dot(first, h)
        gains = {k: dot(a, h) + g for k, a in p.charges.items()}
        check(not any(gains[k] for k in active))
        values = {k: dot(a, h) for k, a in rows.items()}
        check(not any(values[k] for k in keys))
        if proof:
            proof.translation(p, rows, h, g, values, gains)
        result.append(
            {
                "axis": compact(dict(zip(p.table.channels, h, strict=True))),
                "universal": str(g),
                "source_change": compact(gains),
                "ratios": {
                    k: {"numerator": str(h[n + i]), "denominator": str(dot(d, h[:n]))}
                    for i, (k, d) in enumerate(p.drivers.items())
                    if h[n + i] or dot(d, h[:n])
                },
                "response": compact(values),
            }
        )
    return result


def select(p, measured, current):
    """Price the loss of independent translations before opening new readings."""
    from .coherence_rank import pivots

    spent = sum(p.costs.get(k, 0) for k in measured)
    check(spent <= p.budget, "Превышен бюджет")
    vectors = {}
    for k, r in p.table.probes.items():
        if k in measured:
            continue
        vectors[k] = []
        if any(r.band.row):
            for field, key in (("response", k), ("source_change", r.source)):
                v = [sp.Rational(h[field].get(key, "0")) for h in current]
                if any(v):
                    vectors[k].append(v)
    plans = []
    for plan in p.plans():
        add = plan["add"]
        if not set(add) <= vectors.keys() or spent + plan["cost"] > p.budget:
            continue
        rows = [v for k in add for v in vectors[k]]
        rank = len(pivots(sp.Matrix(rows))) if rows else 0
        plans.append(plan | {"remaining": len(current) - rank})

    def score(r):
        return r["remaining"], r["cost"]

    best = min(map(score, plans))
    return {"plans": plans, "optimal": [r["add"] for r in plans if score(r) == best]}


def analyze(p, spec, proof):
    from .orbit_profile import prior

    measured = sorted(set(p.observations) | set(spec.get("bands", spec.get("exact", {}))))
    full = sorted(p.observations + p.probes)
    current = directions(p, measured, proof)
    if proof:
        proof.products(p)
    return {
        "measured": measured,
        "combinations": p.combinations,
        "design": select(p, measured, current),
        "shifts": {
            k: {
                "range": prior(p, k)["ends"],
                "center": str(s.center),
                "radius": str(s.radius),
                "products": s.products,
            }
            for k, s in p.shifts.items()
        },
        "directions": current,
        "with_probes": current if measured == full else directions(p, full, proof),
    }


def summary(info, fit):
    from .calibrate import display

    print("Сдвиги, сохраняющие заряды измеренных источников и показания", len(info["directions"]))
    print("Пробы, устраняющие больше всего сдвигов", info["design"]["optimal"])
    for k, item in info["combinations"].items():
        print("Кандидат", k, "веса поправок", item["weights"])
    for k, s in info["shifts"].items():
        print(k, "исходный интервал", *s["range"], "произведения", list(s["products"].values()))
    for key, label in [("parameters", "Исходные данные"), ("conditional", "После проверки")]:
        if key in fit:
            f = fit[key]
            for k, parts in f["outer"].items():
                for part in parts:
                    a, b = map(display, part["ends"])
                    lo, hi = part["closed"]
                    print(
                        label,
                        k,
                        "точно" if k in f["exact"] else "внешняя оценка",
                        ("[" if lo else "(") + a + ", " + b + ("]" if hi else ")"),
                    )
