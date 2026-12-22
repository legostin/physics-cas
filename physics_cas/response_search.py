"""Exact rational identities, conditional aliases, and joint discrimination."""

from itertools import combinations

import sympy as sp

from . import lab
from .drive_fit import old
from .drive_models import check
from .response_extend import extend
from .response_fit import Region, overlap, predict, signal, train
from .response_models import Pole, q, read, z

FORMAT = "physics-cas/response/1"


def difference(left, right):
    region = Region(left, right)
    a, b = region.rename(left.top, 0), region.rename(right.top, 1)
    c, d = region.rename(left.bottom, 0), region.rename(right.bottom, 1)
    return region, sp.expand(a * d - b * c), c, d


def constraint(left, right, line, order):
    region, expr, _, _ = difference(left, right)
    if line is None:
        eqs = sp.Poly(expr, q, z).coeffs()
    else:
        eqs = [
            v
            for j in range(order + 1)
            for v in sp.Poly(sp.diff(expr, z, j).subs(z, line), q).coeffs()
        ]
    equations = []
    for i, e in enumerate(eqs):
        if e:
            region.eq(f"c{i}", e)
            equations.append(str(sp.factor(e)))
    return region, equations


def identity(left, right, line, order, saved):
    region, eqs = constraint(left, right, line, order)
    rec = region.solve(saved, True)
    rec["equations"] = eqs
    if "conflict" in rec["fit"]:
        return rec | {"status": "impossible"}
    a, b = region.original(rec["fit"]["point"])
    substitutions = dict(zip(region.a + region.b, a + b, strict=True))
    _, f, D, E = difference(left, right)
    f, D, E = [v.subs(substitutions) for v in (f, D, E)]
    if line is not None:
        D, E = D.subs(z, line), E.subs(z, line)
        terms = [sp.diff(f, z, j).subs(z, line) for j in range(order + 1)]
    else:
        terms = [f]
    if any(v.expand() != 0 for v in terms) or D.expand() == 0 or E.expand() == 0:
        return rec | {"status": "unresolved"}
    return rec | {
        "status": "identity" if not region.vars else "witness",
        "point": [list(map(str, a)), list(map(str, b))],
    }


def compare(left, right, lines, saved):
    region, f, D, E = difference(left, right)
    full = identity(left, right, None, 0, old(saved, "global"))
    result = {
        "global": full,
        "cross": str(sp.factor(f)),
        "variables": [str(t) for t in region.a + region.b],
        "lines": {},
        "discovered": [],
    }
    for label, line in lines.items():
        row = {}
        for j in range(2):
            trial = identity(left, right, line, j, old(saved, "lines", label, str(j)))
            row[str(j)] = trial
            if trial["status"] in ("impossible", "unresolved"):
                break
        result["lines"][label] = row
    if f and not region.vars:
        result["discovered"] = [
            {"z": str(expr), "multiplicity": power} for expr, power in roots(f, D, E)
        ]
    return result


def roots(f, D, E):
    """Exact rational loci for fixed systems. Remove wholly singular lines."""
    for factor, power in sp.factor_list(f, q, z)[1]:
        if sp.degree(factor, z) == 1:
            expr = sp.cancel(-factor.subs(z, 0) / factor.coeff(z))
            if all(sp.cancel(t.subs(z, expr)) != 0 for t in (D, E)):
                yield expr, power


def available(p):
    samples = {}
    poles = {}
    for name, m in p.models.items():
        samples[name] = {}
        for key, point in p.points.items():
            try:
                samples[name][key] = signal(m, point)
            except Pole:
                samples[name][key] = None
                poles.setdefault(key, []).append(name)
    return samples, poles


def plans(p, keys):
    total = 0
    # Positive prices give a cheap cardinality bound even for a large menu.
    costs = sorted(p.points[t][-1] for t in keys)
    for size in range(min(len(keys), p.budget) + 1):
        if sum(costs[:size]) > p.budget:
            break
        for subset in combinations(keys, size):
            cost = sum(p.points[t][-1] for t in subset)
            if cost <= p.budget:
                total += 1
                check(total <= 128, "Слишком много планов response")
                yield cost, subset


def pair_names(names):
    for a, b in combinations(names, 2):
        yield a, b, a + "|" + b


def design(p, samples, poles, training, saved):
    active = [k for k, v in training.items() if v["status"] != "excluded"]
    options = [k for k in p.points if k not in p.data and not set(poles.get(k, [])) & set(active)]
    trials = []
    scores = []
    for cost, keys in plans(p, options):
        pairs = {}
        removed = []
        for a, b, name in pair_names(active):
            r = overlap(
                p.models[a],
                p.models[b],
                samples,
                p.data,
                keys,
                old(saved, "trials", len(trials), "pairs", name),
            )
            pairs[name] = r
            if r["status"] == "separated":
                removed.append(name)
        trials.append({"points": list(keys), "cost": cost, "pairs": pairs, "separated": removed})
        scores.append((-len(removed), cost, len(keys), keys))
    i = min(range(len(scores)), key=scores.__getitem__)
    return {
        "active": active,
        "trials": trials,
        "choice": i,
        "selected": trials[i]["points"],
        "separated": trials[i]["separated"],
    }


def study(spec, saved=None):
    p = read(spec)
    samples, poles = available(p)
    check(not set(p.data) & set(poles), "Сингулярность не исключена на обучающих точках")
    models = {}
    training = {}
    forecasts = {}
    for key, m in p.models.items():
        models[key] = m.show() | {"signals": {k: s.show() for k, s in samples[key].items() if s}}
        training[key] = train(m, samples[key], p.data, old(saved, "training", key))
        forecasts[key] = predict(
            m, samples[key], p.data, training[key], old(saved, "forecasts", key)
        )
    structural = {
        name: compare(p.models[a], p.models[b], p.lines, old(saved, "structure", name))
        for a, b, name in pair_names(p.models)
    }
    plan = design(p, samples, poles, training, old(saved, "plan"))
    result = {
        "input": spec,
        "format": FORMAT,
        "models": models,
        "structure": structural,
        "poles": poles,
        "training": training,
        "forecasts": forecasts,
        "plan": plan,
        "extension": extend(p, samples, plan, old(saved, "extension")),
    }
    if "opened" in spec:
        check(
            p.opened and sorted(p.opened) == plan["selected"], "Откройте выбранные точки полностью"
        )
        result["validation"] = {
            name: train(
                p.models[name], samples[name], p.data | p.opened, old(saved, "validation", name)
            )
            for name in plan["active"]
        }
    return result


def audit(r):
    fresh = study(r["input"], r)
    check(lab.encode(fresh) == lab.encode(r), "Не подтверждены свидетельства response")
    return fresh


def observe(r, values):
    check(isinstance(values, dict) and set(values) == {"opened"} and "opened" not in r["input"])
    updated = study(r["input"] | values)
    check(all(updated[k] == v for k, v in r.items() if k != "input"), "Изменился исходный прогноз")
    return updated
