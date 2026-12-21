"""Set inversion, sparse model selection and measurement design with shared parameters."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
from math import gcd

import sympy as sp

from .bands import Band, dot, unit
from .design import Span
from .expressions import Expressions, symbols
from .joint_models import forecast, prepare
from .measure_models import number
from .polytope import extent, support_slope, union, vertices, widest
from .scan import diameter
from .validated import Unresolved


@dataclass(frozen=True)
class Config:
    names: tuple
    initial: tuple
    groups: tuple
    target: int
    optional: tuple
    depth: int
    budget: int


def parse(spec, probes, observed, biases, *, family=False):
    if not isinstance(spec, dict) or set(spec) - {
        "bounds",
        "target",
        "depth",
        "budget",
        "optional",
    }:
        raise ValueError("Проверьте ключи joint")
    domains = spec.get("bounds")
    if not isinstance(domains, dict) or (not domains and not family):
        raise ValueError("Укажите непустую таблицу joint.bounds")
    symbols(list(domains))
    names = tuple(sorted(domains))
    groups = tuple(sorted({p.group for p in probes.values() if biases[p.group].hi > 0}))
    if len(names) + len(groups) > 6:
        raise ValueError("Допускается до шести переменных вместе со сдвигами")
    initial = []
    for k in names:
        v = domains[k]
        if not isinstance(v, list) or len(v) != 2:
            raise ValueError("Для каждой неизвестной нужны две границы")
        d = Span(*map(number, v))
        if d.lo >= d.hi:
            raise ValueError("Нужны строго возрастающие границы")
        initial.append(d)
    target = spec.get("target")
    if not family and target not in names:
        raise ValueError("Укажите целевой параметр joint.target")
    optional = spec.get("optional", [])
    symbols(optional)
    if len(optional) > 4 or set(optional) - set(names):
        raise ValueError("Укажите до четырёх разных имён для исключения")
    if any(not initial[names.index(k)].lo <= 0 <= initial[names.index(k)].hi for k in optional):
        raise ValueError("Для исключаемых коэффициентов требуется допустимый нуль")
    depth = spec.get("depth", 6)
    budget = spec.get("budget", 511)
    if (
        type(depth) is not int
        or not 0 <= depth <= 16
        or type(budget) is not int
        or not 1 <= budget <= 4095
    ):
        raise ValueError("Проверьте depth (0–16) и budget (1–4095)")
    if not family and len({p.cost for k, p in probes.items() if k not in observed}) > 1:
        raise ValueError("Для joint нужны равные стоимости будущих измерений")
    return Config(
        names,
        tuple(initial),
        groups,
        -1 if family else names.index(target),
        tuple(sorted(optional)),
        depth,
        budget,
    )


@dataclass(frozen=True)
class Cell:
    domain: tuple
    signals: dict
    outside: tuple
    inside: tuple
    outer: tuple
    inner: tuple
    reason: str | None = None

    def describe(self):
        return {
            "box": [v.report() for v in self.domain],
            "signals": {k: v.report() for k, v in self.signals.items()},
            "outer_vertices": len(self.outer),
            "inner_vertices": len(self.inner),
            "reason": self.reason,
        }


def restrict(signals, observed, probes, inner):
    return tuple(signals[k].restrict(y, probes[k].error, inner) for k, y in observed.items())


def subdivide(config, cell):
    """Enclose all surviving projections on a 32-part grid, then bisect a widest axis."""
    trimmed = []
    widths = []
    for j, d in enumerate(config.initial):
        old = cell.domain[j]
        projection = extent(x[j] for x in cell.outer)
        step = (old.hi - old.lo) / 32
        a = sp.floor((projection.lo - old.lo) / step)
        b = sp.ceiling((projection.hi - old.lo) / step)
        if a == b:
            a, b = max(0, a - 1), min(32, b + 1)
        lo, hi = old.lo + step * a, old.lo + step * b
        trimmed.append(Span(lo, hi))
        widths.append((hi - lo) / (d.hi - d.lo))
    i = max(range(len(widths)), key=widths.__getitem__)
    d = trimmed[i]
    for part in (Span(d.lo, d.mid()), Span(d.mid(), d.hi)):
        trimmed[i] = part
        yield tuple(trimmed)


def contract(config, setups, probes, biases, observed, step, order, *, evaluate=forecast):
    offsets = tuple(biases[k] for k in config.groups)
    queue = deque([(config.initial, 0)])
    visited = pruned = limited = 0
    leaves = []
    while queue:
        box, level = queue.popleft()
        visited += 1
        domain = (*box, *offsets)
        try:
            signals = evaluate(setups, config.names, box, config.groups, step, order)
        except Unresolved as exc:
            cell = Cell(domain, {}, (), (), vertices(domain, ()), (), str(exc))
            refine = True
        else:
            necessary = restrict(signals, observed, probes, False)
            outer = vertices(domain, necessary)
            if not outer:
                pruned += 1
                continue
            sufficient = restrict(signals, observed, probes, True)
            inner = vertices(domain, sufficient)
            cell = Cell(domain, signals, necessary, sufficient, outer, inner)
            refine = any(8 * v.error > probes[k].error for k, v in signals.items())
        if box and refine and level < config.depth and visited + len(queue) + 2 <= config.budget:
            queue.extend((child, level + 1) for child in subdivide(config, cell))
        else:
            limited += int(refine)
            leaves.append(cell)
    return leaves, {"visited": visited, "pruned": pruned, "refinement_limited": limited}


def project(cells, direction, inside):
    intervals = []
    for c in cells:
        pts = c.inner if inside else c.outer
        if pts:
            intervals.append(extent(dot(direction, x) for x in pts))
    return union(intervals)


def projection(cells, direction):
    inner, outer = (project(cells, direction, k) for k in (True, False))
    return {
        "inner": [v.report() for v in inner],
        "outer": [v.report() for v in outer],
        "diameter": [str(v[-1].hi - v[0].lo) if v else "0" for v in (inner, outer)],
    }


def relation(config, cells):
    """Find a sparse, short integer direction in normalized coordinates."""
    if len(config.names) < 2 or not cells or not any(c.inner for c in cells):
        return None
    dim = len(config.names)
    # Normalize each physical coordinate to the same prior width. Exclude single axes.
    directions = []
    for n in range(2, min(dim, 3) + 1):
        for axes in combinations(range(dim), n):
            for weights in product((1, 2, 3), *((-3, -2, -1, 1, 2, 3) for _ in axes[1:])):
                if gcd(*weights) != 1 or sum(map(abs, weights)) > 5:
                    continue
                coeffs = [sp.S.Zero] * len(cells[0].domain)
                for j, k in zip(axes, weights, strict=True):
                    d = config.initial[j]
                    coeffs[j] = k / (d.hi - d.lo)
                directions.append((tuple(coeffs), sum(map(abs, weights))))
    pts = {x for c in cells for x in c.outer}

    def score(item):
        row, norm = item
        r = extent(dot(row, x) for x in pts)
        return (r.hi - r.lo) / norm, norm, row

    ratio, _, row = min(map(score, directions))
    pivot = next(c for c in row if c)
    row = tuple(c / pivot for c in row)
    return {
        "searched": len(directions),
        "coefficients": {k: str(row[i]) for i, k in enumerate(config.names) if row[i]},
        "relative_width": str(ratio),
        **projection(cells, row),
    }


def equations(data, config, omitted):
    """Display the reduced equations. Domain restrictions still belong to the parent model."""
    model = next(iter(data["models"].values()))
    if data["kind"] == "radial":
        if "flow" not in model:
            return {}
        flow = model["flow"]
        variables = ["s", *sorted(flow["initial"]), *config.names]
        source = {f"d{k}/ds": v for k, v in flow["derivative"].items()}
        source.update({k: flow[k] for k in ("gauge", "energy")})
    else:
        spec = model["lab"]
        variables = list(spec["variables"])
        if spec["kind"] != "flow":
            variables.extend("v" + k for k in spec["variables"])
        variables.extend(spec.get("parameters", []))
        source = {"output." + k: v for k, v in data["outputs"].items()}
        if spec["kind"] == "flow":
            source.update(
                {"d" + k + "/dt": v for k, v in zip(spec["variables"], spec["rates"], strict=True)}
            )
        elif spec["kind"] == "lagrangian":
            source["L"] = spec["lagrangian"]
        if spec.get("radius"):
            return {}
    env = Expressions(symbols(variables))
    zero = {sp.Symbol(k): sp.S.Zero for k in omitted}
    return {k: str(env.parse(v).xreplace(zero)) for k, v in source.items()}


def predict(regions, probes, observed):
    if not regions or any(c.reason for c, _ in regions):
        return {}
    result = {}
    for key, p in probes.items():
        if key in observed:
            continue
        ranges = []
        for cell, pts in regions:
            f = cell.signals[key]
            ranges.append(extent(map(f.value, pts)).pad(p.error + f.error))
        result[key] = [v.report() for v in union(ranges)]
    return result


def alternatives(data, config, cells, probes, observed):
    """Search nested submodels by fixing omitted coefficients exactly to zero."""
    if not config.optional:
        return []
    result = []
    for size in range(len(config.optional) + 1):
        for selected in combinations(config.optional, size):
            omitted = [k for k in config.optional if k not in selected]
            zeros = [config.names.index(k) for k in omitted]
            status = "REJECTED"
            point = None
            regions = []
            for idx, cell in enumerate(cells):
                if any(not cell.domain[j].lo <= 0 <= cell.domain[j].hi for j in zeros):
                    continue
                fixed = [Band(unit(len(cell.domain), j), 0, 0) for j in zeros]
                outer = cell.outer if not fixed else vertices(cell.domain, (*cell.outside, *fixed))
                if not outer:
                    continue
                regions.append((cell, outer))
                if point is not None:
                    continue
                status = "UNRESOLVED"
                if cell.inner:
                    pts = cell.inner if not fixed else vertices(cell.domain, (*cell.inside, *fixed))
                    if pts:
                        status = "COMPATIBLE"
                        point = {"cell": idx, "values": list(map(str, pts[0]))}
            result.append(
                {
                    "allowed": list(selected),
                    "status": status,
                    "witness": point,
                    "equations": equations(data, config, omitted),
                    "predictions": predict(regions, probes, observed),
                }
            )
    return result


def polygon(cell, idx, p, target, inner):
    f = cell.signals[p.name]
    r = p.error - f.error if inner else p.error + f.error
    if r < 0:
        return []
    return [
        (f.value(x) + e, x[target], idx, x)
        for x in (cell.inner if inner else cell.outer)
        for e in (-r, r)
    ]


def rounded(v):
    scale = 10**12
    return Span(sp.floor(v.lo * scale) / scale, sp.ceiling(v.hi * scale) / scale)


def boxes(polygons, k):
    """Outward rectangles in the coordinates (target - k * reading, reading)."""
    return [
        (rounded(extent(x - k * y for y, x, *_ in poly)), rounded(extent(y for y, *_ in poly)))
        for poly in polygons
    ]


def plan(config, cells, probes, observed):
    if not any(c.inner for c in cells) or any(c.reason for c in cells):
        return None
    scores = {}
    for key, p in probes.items():
        if key in observed:
            continue
        outer = [polygon(c, i, p, config.target, False) for i, c in enumerate(cells)]
        inner = [polygon(c, i, p, config.target, True) for i, c in enumerate(cells)]
        points = [(y, x) for poly in outer for y, x, *_ in poly]
        slope = support_slope(points)
        slope = sp.floor(slope * 10**9) / 10**9

        def envelope(k, polys=outer):
            ranges = boxes(polys, k)
            return diameter(ranges)[0], k, ranges

        upper, k, ranges = min(envelope(t) for t in {sp.S.Zero, slope})
        witness = widest(inner)
        lower = witness[0] if witness else sp.S.Zero
        if lower > upper:
            raise ArithmeticError("Несовместимые оценки диаметра")
        scores[key] = {
            "lower": str(lower),
            "upper": str(upper),
            "slope": str(k),
            "boxes": [[a.report(), b.report()] for a, b in ranges],
            "shared": None
            if not witness
            else {
                "reading": str(witness[1][0]),
                "points": [{"cell": i, "values": list(map(str, x))} for _, _, i, x in witness[1:]],
            },
        }
    if not scores:
        return None
    best = min(scores, key=lambda k: (sp.Rational(scores[k]["upper"]), k))
    upper = sp.Rational(scores[best]["upper"])
    return {
        "next": best,
        "minimax_certified": all(
            upper <= sp.Rational(v["lower"]) for k, v in scores.items() if k != best
        ),
        "bounds": scores,
    }


def solve(spec, data, models, scenes, probes, biases, observed, step, order):
    config = parse(spec, probes, observed, biases)
    if len(models) != 1 or not isinstance(models[0][1], dict):
        raise ValueError("Для joint нужна одна параметрическая модель")
    setups = prepare(data, models[0][1], scenes, probes, config.names)
    cells, counts = contract(config, setups, probes, biases, observed, step, order)
    if not cells:
        status = "REJECTED"
    elif any(c.reason for c in cells) or not any(c.inner for c in cells):
        status = "UNRESOLVED"
    else:
        status = "ENCLOSED"
    dim = len(config.names) + len(config.groups)
    candidates = alternatives(data, config, cells, probes, observed)
    compatible = [r for r in candidates if r["status"] == "COMPATIBLE"]
    minimum = None
    if compatible:
        n = min(len(v["allowed"]) for v in compatible)
        minimum = {
            "count": n,
            "supports": [v["allowed"] for v in compatible if len(v["allowed"]) == n],
            "certified": all(
                len(v["allowed"]) >= n or v["status"] == "REJECTED" for v in candidates
            ),
        }
    return {
        "status": status,
        "coordinates": [*config.names, *("bias." + k for k in config.groups)],
        "target": config.names[config.target],
        "search": counts,
        "projections": {k: projection(cells, unit(dim, i)) for i, k in enumerate(config.names)},
        "relation": relation(config, cells),
        "models": candidates,
        "minimum": minimum,
        "predictions": predict([(c, c.outer) for c in cells], probes, observed),
        "recommendation": plan(config, cells, probes, observed),
        "cells": [c.describe() for c in cells],
    }
