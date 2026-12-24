"""Compile joint forecasts as unions of rational polyhedra, including shared drifts."""

import re
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product

from .bridge_models import num
from .campaign_closure import restore, sections, variants
from .contrast import dot
from .expressions import symbols
from .latent_fit import realize, strings, witness
from .latent_lp import add_eq, constraints, group, linear, negate, prepare, vector
from .latent_models import axis, read


def check(ok, message="Проверьте условия задачи campaign"):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Probe:
    weights: tuple
    drift: tuple
    error: Q
    cost: int


@dataclass(frozen=True)
class Piece:
    rows: list
    signals: dict
    point: tuple


@dataclass
class Problem:
    probes: dict
    observed: dict
    budget: int
    labels: tuple
    names: tuple
    source: object
    holes: dict
    sections: dict

    @property
    def spent(self):
        return sum(self.probes[k].cost for k in self.observed)


def mask(raw):
    check(isinstance(raw, dict) and not {"anchor", "profile", "target"} & raw.keys())
    rows, hidden = {}, {}
    for name, record in raw["rows"].items():
        check(isinstance(record, list) and len(record) == 2 and isinstance(record[1], list))
        frame, values = record
        check(values.count("?") <= 1, "За один раз скрывайте не более одного отсчёта в строке")
        if "?" in values:
            hidden[name] = values.index("?")
        rows[name] = [frame, ["0" if x == "?" else x for x in values]]
    model = read(raw | {"rows": rows})
    check(1 <= len(hidden) <= 10, "Нужны от 1 до 10 пропущенных отсчётов")
    holes = {}
    for r in model.rows:
        if r.name not in hidden:
            continue
        j = hidden[r.name]
        v = r.frame[j]
        if not holes:
            normal = v
            pivot = next(i for i, x in enumerate(v) if x)
        scale = v[pivot] / normal[pivot]
        check(
            all(y == scale * x for x, y in zip(normal, v, strict=True)),
            "Направления пропущенных отсчётов должны быть параллельны",
        )
        holes[r.name] = (j, scale)
    return model, holes


def reading(value):
    # Agreement witnesses can have much longer numerators than the raw inputs.
    if isinstance(value, str) and re.fullmatch(r"-?[0-9]{1,2048}(?:/[1-9][0-9]{0,2047})?", value):
        return Q(value)
    return num(value)


def parse(spec):
    check(
        isinstance(spec, dict)
        and {"budget", "probes"}
        <= spec.keys()
        <= {"budget", "probes", "observed", "latent", "clouds", "axes", "denominator", "checks"}
    )
    check(type(spec["budget"]) is int and 0 <= spec["budget"] <= 10**7)
    check(type(spec.get("denominator", 1)) is int and 1 <= spec.get("denominator", 1) <= 10000)
    if "latent" in spec:
        check(not {"axes", "clouds"} & spec.keys())
        source, holes = mask(spec["latent"])
        names = tuple(holes)
        labels = tuple(source.supports())
    else:
        symbols(spec["axes"])
        names = tuple(spec["axes"])
        check(1 <= len(names) <= 10 and isinstance(spec["clouds"], dict))
        symbols(list(spec["clouds"]))
        source = {}
        for k, points in sorted(spec["clouds"].items()):
            check(isinstance(points, list) and 1 <= len(points) <= 16)
            check(all(isinstance(row, list) and len(row) == len(names) for row in points))
            source[k] = [tuple(map(num, row)) for row in points]
        labels = tuple((k,) for k in source)
        holes = {}
    check(1 <= len(labels) <= 16, "Слишком много конкурирующих наборов, предел 16")
    raw = spec["probes"]
    check(isinstance(raw, dict) and 1 <= len(raw) <= 10)
    symbols(list(raw))
    drifts = set()
    for item in raw.values():
        check(
            isinstance(item, dict)
            and {"weights", "error"} <= item.keys() <= {"weights", "error", "cost", "drift"}
        )
        check(isinstance(item.get("drift", {}), dict))
        drifts.update(item.get("drift", {}))
    drifts = sorted(drifts)
    symbols(drifts)
    check(len(drifts) <= 5)
    probes = {}
    for key, item in sorted(raw.items()):
        w = item["weights"]
        check(isinstance(w, dict) and w.keys() <= set(names))
        weights = tuple(num(w.get(k, "0")) for k in names)
        bias = tuple(num(item.get("drift", {}).get(k, "0")) for k in drifts)
        cost = item.get("cost", 1)
        error = num(item["error"])
        check(
            (any(weights) or any(bias)) and type(cost) is int and 1 <= cost <= 10**7 and error > 0
        )
        probes[key] = Probe(weights, bias, error, cost)
    logs = spec.get("observed", {})
    check(isinstance(logs, dict) and logs.keys() <= probes.keys())
    out = Problem(
        probes,
        {k: reading(logs[k]) for k in sorted(logs)},
        spec["budget"],
        labels,
        names,
        source,
        holes,
        sections(source, holes or None, spec.get("checks", {})),
    )
    check(out.spent <= out.budget, "Измерения выходят за пределы бюджета")
    return out


def append_readings(p, rows, coords):
    """Add each free drift only once, even after several observed measurements."""
    signals = {}
    extra = (Q(0),) * len(next(iter(p.probes.values())).drift)
    rows = [(a + extra, b) for a, b in rows]
    for key, probe in p.probes.items():
        values = tuple(dot(probe.weights, col) for col in zip(*coords, strict=True))
        signals[key] = values + probe.drift
        if key in p.observed:
            z = p.observed[key]
            rows.extend([(signals[key], z + probe.error), (negate(signals[key]), probe.error - z)])
    return rows, signals


def check_piece(p, rows, coords, tag, proof, pieces, log):
    rows, signals = append_readings(p, rows, coords)
    zero = (Q(0),) * len(rows[0][0])
    sol = linear(rows, zero)
    if "conflict" in sol:
        if proof:
            proof.exclusion(rows, sol["conflict"])
        log.append(tag | sol)
        return None
    point = vector(sol, "point")
    if proof:
        proof.feasible(rows, point)
    pieces.append(Piece(rows, signals, point))
    log.append(tag | {"point": strings(point)})
    return point


def latent_pieces(p, label, proof, pieces, log):
    q = p.source
    key = p.names[0]
    j = p.holes[key][0]
    normal = next(r.frame[j] for r in q.rows if r.name == key)
    silent = group(replace(q, missing=(key, j, normal)), label, "silent")
    if proof:
        proof.blind(replace(q, missing=(key, j, normal)), silent)
    n = len(p.names)
    if witness(silent) is not None:
        # A blind normal makes every completion possible, including combinations.
        rows = [((Q(0),) * n, Q(0))]
        check_piece(p, rows, [axis(n, i) for i in range(n)], {"blind": True}, proof, pieces, log)
        return silent
    blocks, mixed, _, zero, indices = prepare(q, label, "base")
    chart = normal + (Q(0),) * len(label)
    setup = blocks, mixed, chart, zero, indices
    d = len(chart)
    coords = [axis(d + n, d + j) for j in range(n)]
    offsets = {name: (k, v[1]) for k, (name, v) in enumerate(p.holes.items())}
    tails = {}
    for row in q.rows:
        tail = (Q(0),) * n
        if row.name in offsets:
            slot, scale = offsets[row.name]
            tail = tuple(scale * x for x in axis(n, slot))
        tails[row.name] = tail

    def visit(signs, branch):
        check(len(log) < 4096, "Слишком много ветвей знаков")
        tag = {"signs": list(signs), "split": list(branch)}
        rows = constraints(q, "project", setup, signs, branch, completions=tails)
        # A feasible triangle relaxation does not justify using the whole cell.
        # Split every remaining mixed sign before admitting a piece to the planner.
        if len(branch) < len(mixed):
            relaxed, _ = append_readings(p, rows, coords)
            sol = linear(relaxed, (Q(0),) * len(relaxed[0][0]))
            if "conflict" in sol:
                if proof:
                    proof.exclusion(relaxed, sol["conflict"])
                log.append(tag | sol)
                return
            for s in (-1, 1):
                visit(signs, branch + (s,))
            return
        point = check_piece(p, rows, coords, tag, proof, pieces, log)
        if point is not None and len(pieces) == 1:
            # Complete the raw table, then validate the actual rank decomposition.
            changed = []
            for r in q.rows:
                entries = list(r.values)
                if r.name in offsets:
                    entries[p.holes[r.name][0]] = (point[d + offsets[r.name][0]], Q(0))
                changed.append(replace(r, values=tuple(entries)))
            log[-1]["model"] = realize(replace(q, rows=tuple(changed)), label, "base", point[:d])

    for signs in product((-1, 1), repeat=len(indices)):
        if any(x * s > 0 for x, s in zip(normal, signs[: q.n], strict=True)):
            visit(signs, ())
    return silent


def compile_models(p, proof=None):
    models = {}
    trials = []
    if proof:
        for section in p.sections.values():
            if section.conflict:
                proof.exclusion(section.rows, section.conflict)
            for point in section.points:
                proof.feasible(section.rows, point)
    for i, label in enumerate(p.labels):
        pieces, log = [], []
        entry = {"effects": list(label), "regions": log}
        if p.holes:
            entry["blind_checks"] = []
            for k, (variant, changes) in enumerate(variants(p)):
                branch = []
                entry["blind_checks"].append(latent_pieces(variant, label, proof, pieces, branch))
                for record in branch:
                    if "model" in record:
                        restore(record["model"], changes)
                    log.append({"variant": k, **record})
                if any(record.get("blind") for record in branch):
                    break
        else:
            points = p.source[label[0]]
            k = len(points)
            rows = [(negate(axis(k, j)), Q(0)) for j in range(k)]
            add_eq(rows, (Q(1),) * k, Q(1))
            check_piece(p, rows, list(zip(*points, strict=True)), {}, proof, pieces, log)
        if pieces:
            models[i] = pieces
        entry["pieces"] = len(pieces)
        trials.append(entry)
    return models, trials
