"""Simultaneous outer enclosures and realized inner sets from noisy multi-source data."""

from fractions import Fraction as Q
from itertools import product

from . import orbit_profile
from .coherence_fit import span, union
from .coherence_models import bounds
from .contrast import dot
from .latent_lp import add_eq, linear, vector
from .orbit_cuts import outer
from .orbit_fiber import branch
from .orbit_inside import fill
from .orbit_laws import laws
from .orbit_models import check


def form(row):
    return tuple(map(Q, row.band.row))


def readings(p, bands):
    check(isinstance(bands, dict) and bands.keys() <= set(p.observations + p.probes))
    check(sum(p.costs.get(k, 0) for k in bands) <= p.budget, "Превышен бюджет")
    check(len(p.drivers) <= 6, "Для обращения разрешено не более шести поправок")
    data = {}
    for name, r in (p.table.observations | p.table.probes).items():
        if name not in bands and name not in p.observations:
            continue
        lo, hi = Q(r.band.lo), Q(r.band.hi)
        if name in bands:
            a, b = map(Q, bounds(bands[name]))
            if name in p.observations:
                check(lo <= a <= b <= hi, "Уточнение выходит за исходную полосу")
            else:
                check(b - a <= hi - lo, "Интервал шире заявленной погрешности")
            lo, hi = a, b
        data[name] = (r.source, form(r), lo, hi)
    return data


def signs_for(p):
    return product((-1, 1), repeat=len(p.drivers))


def silent(p, data, goal, proof):
    """If all bands contain zero, a silent direction can give the entire real line."""
    rows = []
    for _, a, _, _ in data.values():
        add_eq(rows, a + (Q(0),), Q(0))
    add_eq(rows, goal, Q(1))
    add_eq(rows, (Q(0),) * (len(goal) - 1) + (Q(1),), Q(1))
    for signs in signs_for(p):
        cuts = branch(p, rows, signs)
        sol = linear(cuts, (Q(0),) * len(goal))
        if "point" not in sol:
            continue
        x = vector(sol, "point")
        check(all(dot(a, x) <= b for a, b in cuts))
        if proof:
            proof.feasible(cuts, x)
        return {"direction": list(map(str, x[:-1])), "signs": list(signs)}
    return None


def search(p, data, ref, goals, proof, states=None, *, profiles=False):
    required = sorted({s for s, a, lo, hi in data.values() if not lo <= 0 <= hi})
    records = []
    inner = {k: [] for k in goals}
    outer_sets = {k: [] for k in goals}
    result = {"branches": records, "requires_zero_case": ref not in required, "silent": {}}
    if not required:
        for k, v in goals.items():
            w = silent(p, data, v, proof)
            if w:
                result["silent"][k] = w
            piece = span([None, None], [False, False]) if w else span([0, 0], [True, True])
            inner[k].append(piece)
            outer_sets[k].append(piece)
    active = {k: v for k, v in goals.items() if k not in result["silent"]}
    charts = [(ref, None)] if active or not goals and required else []
    if required and ref not in required:
        # If the reference vanishes, pivot on a source known to be nonzero.
        charts.append((required[0], ref))
    for source, zero in charts:
        targets = active if zero is None else {}
        for signs in signs_for(p):
            rec, state = outer(p, source, data, signs, zero, targets, proof)
            records.append(rec)
            if state is None:
                continue
            if states is not None:
                states.append((rec, state))
            extra = (
                orbit_profile.project_modes(p, state[1], rec, proof)
                if profiles and required
                else ()
            )
            fill(p, rec, state, targets, proof, extra)
            if profiles and required:
                orbit_profile.attained(p, rec)
            if zero is not None:
                for key in active:
                    p0 = span([0, 0], [True, True])
                    outer_sets[key].append(p0)
                    if rec["models"]:
                        inner[key].append(p0)
            for k, d in rec["bounds"].items():
                outer_sets[k].append(d["interval"])
                inner[k].extend(rec.get("inner", {}).get(k, []))
    exists = not required or any(r.get("models") for r in records)
    possible = not required or any("bounds" in r for r in records)
    result["zero_model"] = not required
    result["status"] = "feasible" if exists else "unresolved" if possible else "incompatible"
    result["inner"] = {k: union(v) for k, v in inner.items()}
    result["outer"] = {k: union(v) for k, v in outer_sets.items()}
    if profiles:
        result["parameters"] = orbit_profile.collect(p, records, zero=not required)
    return result


def infer(p, bands, tested, proof, repeat=None):
    check(tested is None or tested and tested.keys() <= set(p.targets))
    data = readings(p, bands)
    by_source = {}
    for k, r in p.table.targets.items():
        by_source.setdefault(r.source, {})[k] = form(r) + (Q(0),)
    states = {s: [] for s in by_source}
    ref = max(by_source, key=lambda s: sum(k == s for k, *_ in data.values()))
    records = {
        s: search(p, data, s, goals, proof, states[s], profiles=bool(p.shifts) and s == ref)
        for s, goals in by_source.items()
    }
    out = {"sources": records, "laws": laws(p, data, proof)}
    if p.shifts:
        out["parameters"] = records[ref]["parameters"]
    if repeat is not None:
        from .orbit_repeat import design

        out["repeat"] = design(p, data, repeat, out, states, proof)
    statuses = {rec["status"] for rec in records.values()}
    check(not ("feasible" in statuses and "incompatible" in statuses))
    if "incompatible" in statuses:
        return out | {"status": "incompatible"}
    for field in ("inner", "outer"):
        out[field] = {k: v for rec in records.values() for k, v in rec[field].items()}
    out["status"] = "forecast" if "feasible" in statuses else "unresolved"
    out["exact"] = [k for k in p.targets if out["inner"][k] and out["inner"][k] == out["outer"][k]]
    if tested is not None:
        combined = data.copy()
        for k in sorted(tested):
            r = p.table.targets[k]
            combined[k] = (r.source, form(r), *map(Q, bounds(tested[k])))
        required = [s for s, a, lo, hi in combined.values() if not lo <= 0 <= hi]
        source = max(required, key=required.count) if required else next(iter(records))
        # The two extremes in D provide interior candidates for a joint fit.
        square = (Q(0),) * len(p.table.channels) + (Q(1),)
        joint = search(
            p, combined, source, {"D": square} if required else {}, proof, profiles=bool(p.shifts)
        )
        if p.shifts:
            out["conditional"] = joint["parameters"]
        out["joint"] = joint
        out["status"] = {
            "feasible": "retained",
            "incompatible": "refuted",
            "unresolved": "unresolved",
        }[joint["status"]]
    return out


def update(spec, p, changes):
    from .calibrate_models import ratio

    if changes.keys() == {"repeat"}:
        return spec | changes
    check(
        changes.keys() == {"narrow"} and isinstance(changes["narrow"], dict) and changes["narrow"]
    )
    data = readings(p, spec["bands"])
    revised = spec["bands"].copy()
    for k, raw in changes["narrow"].items():
        check(k in data)
        _, _, lo, hi = data[k]
        a, b = map(Q, bounds(raw))
        if "repeat" in spec:
            errors = spec["repeat"]["errors"]
            check(
                len(changes["narrow"]) == 1 and k in errors and b - a <= 2 * ratio(errors[k]),
                "Нужно одно измерение с заявленной точностью",
            )
        left, right = max(lo, a), min(hi, b)
        check(left <= right, "Повторное измерение не пересекает исходную полосу")
        revised[k] = [str(left), str(right)]
    return {k: v for k, v in spec.items() if k != "repeat"} | {"bands": revised}


def summary(report):
    from .calibrate import display

    def render(part):
        a, b = part["ends"]
        lo, hi = part["closed"]
        return (
            ("[" if lo else "(")
            + (display(a) if a else "-∞")
            + ", "
            + (display(b) if b else "+∞")
            + ("]" if hi else ")")
        )

    print("По совместным полосам", report["status"])
    for k, group in report["laws"].items():
        print(
            k, "формул", len(group), "с ненулевым знаменателем", sum(law["safe"] for law in group)
        )
    for k, ranges in report.get("outer", {}).items():
        print(k, "внешняя оценка", *map(render, ranges))
        print(k, "подтверждено моделями", *map(render, report["inner"][k]))
    if "repeat" in report:
        trial = report["repeat"]
        print("Повторное измерение", trial.get("best") or trial["status"])
        for k, d in trial.get("candidates", {}).items():
            print(
                k,
                "радиус от",
                display(d["lower"]),
                "до",
                display(d["upper"]) if d["upper"] else "∞",
            )
