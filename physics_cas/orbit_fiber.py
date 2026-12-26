"""Reconstruct the full prediction set for exact readings with identifiable gain ratios."""

from fractions import Fraction as Q
from itertools import product

from . import orbit_profile
from .calibrate_models import ratio
from .coherence_fit import interior, project, solve, union
from .coherence_models import bounds
from .latent_lp import add_eq, negate, vector
from .latent_models import axis
from .orbit_design import realize
from .orbit_models import check
from .orbit_resolution import complete, resolve


def recover(p, ref, readings, proof):
    """Determine inverse source gains relative to ref using only the measured rows."""
    n = len(p.table.channels)
    used = sorted({s for s, _, _ in readings} | {r.source for r in p.table.targets.values()})
    size = n + len(used)
    inverse = {s: axis(size, n + i) for i, s in enumerate(used)}
    if {s for s, _, y in readings if y} != set(used):
        return {"status": "unresolved", "reason": "possibly_zero_source"}
    rows = []
    add_eq(rows, inverse[ref], Q(1))
    for s, a, y in readings:
        add_eq(rows, a + tuple(-y * w for w in inverse[s][n:]), Q(0))
    records = {}
    ratios = {}
    for s, v in inverse.items():
        lo = solve(rows, negate(v), proof, rays=True)
        if "conflict" in lo:
            return {"status": "incompatible", "conflict": lo}
        hi = solve(rows, v, proof, rays=True)
        records[s] = [lo, hi]
        if "ray" in lo or "ray" in hi or -Q(lo["value"]) != Q(hi["value"]):
            return {"status": "unresolved", "reason": "free_ratio", "bounds": records}
        if Q(hi["value"]) == 0:
            return {"status": "incompatible", "reason": "zero_inverse", "bounds": records}
        ratios[s] = str(1 / Q(hi["value"]))
    return {"status": "identified", "ratios": ratios, "bounds": records}


def constraints(p, ref, ratios, readings, tested):
    m = len(p.table.channels)
    rows = []
    for s, a, y in readings:
        add_eq(rows, a + (Q(0),), y / ratios[s])
    for s, v in p.charges.items():
        if s != ref and s in ratios:
            h = tuple(x - y for x, y in zip(p.charges[ref], v, strict=True))
            add_eq(rows, h + (ratios[s] - 1,), Q(0))
    positive = axis(m + 1, m)
    rows.append((negate(positive), Q(0)))
    goals = {}
    for k, r in p.table.targets.items():
        a = tuple(Q(x) * ratios[r.source] for x in r.band.row) + (Q(0),)
        goals[k] = a
        if k in tested:
            lo, hi = map(Q, bounds(tested[k]))
            rows.extend([(a, hi), (negate(a), -lo)])
    return rows, goals, {"square": positive}


def branch(p, rows, signs):
    out = list(rows)
    for i, (d, sign) in enumerate(zip(p.drivers.values(), signs, strict=True)):
        for side in (-1, 1):
            tail = tuple(Q(side * (j == i)) for j in range(len(signs)))
            out.append((tuple(-sign * v for v in d) + tail + (Q(0),), Q(0)))
    return out


def infer(p, data, tested, proof):
    check(
        isinstance(data, dict)
        and set(p.observations) <= data.keys() <= set(p.observations + p.probes)
    )
    check(tested is None or isinstance(tested, dict) and tested and tested.keys() <= set(p.targets))
    check(sum(p.costs.get(k, 0) for k in data) <= p.budget, "Превышен бюджет")
    check(len(p.drivers) <= 6, "Для обращения разрешено не более шести поправок")
    readings = []
    for k, v in sorted(data.items()):
        r = (p.table.observations | p.table.probes)[k]
        y = ratio(v)
        check(
            k not in p.observations or r.band.lo <= y <= r.band.hi,
            "Точное значение вне исходной полосы",
        )
        readings.append((r.source, tuple(map(Q, r.band.row)), y))
    ref = p.table.targets[p.targets[0]].source
    gain = recover(p, ref, readings, proof)
    report = {"reference": ref, "gains": gain}
    if gain["status"] != "identified":
        return report | {"status": gain["status"]}
    ratios = {s: Q(v) for s, v in gain["ratios"].items()}

    def run(opened):
        base, goals, axes = constraints(p, ref, ratios, readings, opened)
        log = []
        for signs in product((-1, 1), repeat=len(p.drivers)):
            rows = branch(p, base, signs)
            margin, ok = interior(rows, axes, proof)
            item = {"signs": list(signs), "margin": margin}
            log.append(item)
            if not ok:
                continue
            point = vector(margin, "point")[:-1]
            full = complete(p, ref, point)
            check(all(full[k] == v for k, v in ratios.items()))
            item["model"] = realize(p, ref, point[:-1], point[-1], full)
            if proof:
                proof.model(p, point[:-1], item["model"], full)
            if p.shifts:
                orbit_profile.project_modes(p, rows, item, proof)
            if not opened:
                item["targets"] = {k: project(rows, axes, v, proof) for k, v in goals.items()}
        return log

    report["branches"] = run({})
    active = [rec for rec in report["branches"] if "model" in rec]
    if not active:
        return report | {"status": "incompatible"}
    report["ranges"] = {k: union([a["targets"][k]["interval"] for a in active]) for k in p.targets}
    if p.shifts:
        report["parameters"] = orbit_profile.collect(p, active, exact=True)
    report["resolution"] = resolve(p, ref, readings, ratios, data, report["ranges"], proof)
    if tested:
        report["joint"] = run(tested)
        if p.shifts:
            report["conditional"] = orbit_profile.collect(p, report["joint"], exact=True)
        return report | {
            "status": "retained" if any("model" in b for b in report["joint"]) else "refuted"
        }
    return report | {"status": "forecast"}
