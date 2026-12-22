"""Find small departures from a shared geometry and test them by joint readings."""

import json
from fractions import Fraction as Q
from itertools import combinations, product

from . import lab, products
from .optics_models import Record, check, read
from .products import Band, Log
from .response_search import plans


def classify(rows, inner):
    outer = products.fit(rows)
    if "conflict" in outer:
        return {"status": "excluded", **outer}
    if inner is None:
        return {"status": "unresolved", "outer": outer}
    fit = outer if rows == inner else products.fit(inner)
    if "point" in fit:
        return {"status": "compatible", "point": fit["point"]}
    return {"status": "unresolved", "outer": outer, "inner": fit}


def status(items):
    return next(
        (s for s in ("compatible", "unresolved") if any(t["status"] == s for t in items)),
        "excluded",
    )


def cases(p, opened):
    added = []
    if opened:
        for key, y in sorted(p.opened.items()):
            token, eta, _ = p.points[key]
            band = (y / eta, y * eta)
            added.append(Record(key, token, band, band))
    return [(*rows, *added) for rows in p.cases]


def analyze(p, opened):
    records = cases(p, opened)
    results = {}
    for name, m in p.models.items():
        rows = m.rows(records[0])
        summary = {
            "variables": m.variables,
            "support": list(m.terms),
            "identities": products.relations(rows),
            "branches": [],
        }
        for i, case in enumerate(records):
            rows = m.rows(case)
            inner = m.rows(case, True) if all(r.inner for r in case) else None
            branch = {"index": i, **classify(rows, inner)}
            if branch["status"] != "excluded":
                branch["queries"] = {
                    key: products.project(rows, m.vector(token))
                    for key, token in sorted(p.queries.items())
                }
            summary["branches"].append(branch)
        summary["status"] = status(summary["branches"])
        results[name] = summary
    remaining = [
        name for name, m in results.items() if name != "diagonal" and m["status"] != "excluded"
    ]
    size = min((len(p.models[m].terms) for m in remaining), default=None)
    minimal = [m for m in remaining if len(p.models[m].terms) == size]
    return {"models": results, "remaining": remaining, "minimum_possible": size, "minimal": minimal}


def joint(p, left, right, i, j, keys, inner=False):
    """Each side has its own parameters and may use any surviving sign branch."""
    a, b = p.models[left], p.models[right]
    first, second = p.cases[i], p.cases[j]
    if inner and any(not t.inner for t in first + second):
        return None

    def zeros(v):
        return (Q(0),) * len(v.variables)

    rows = [Band("L." + r.name, r.row + zeros(b), r.lo, r.hi) for r in a.rows(first, inner)]
    rows.extend(Band("R." + r.name, zeros(a) + r.row, r.lo, r.hi) for r in b.rows(second, inner))
    for k in keys:
        token, eta, _ = p.points[k]
        goal = a.vector(token) + tuple(-v for v in b.vector(token))
        rows.append(Band("test." + k, goal, 1 / eta**2, eta**2))
    return tuple(rows)


def common(p, left, right, point, keys):
    a, b = p.models[left], p.models[right]
    n = len(a.variables)
    x, y = tuple(map(Log.parse, point[:n])), tuple(map(Log.parse, point[n:]))
    out = {}
    for k in keys:
        token, eta, _ = p.points[k]
        u = products.log(products.dot(a.vector(token), x))
        v = products.log(products.dot(b.vector(token), y))
        z = max(u, v) - Log(eta)
        check(z <= min(u, v) + Log(eta))
        out[k] = z.show()
    return out


def compare(p, study, left, right, keys):
    choices = [
        [r["index"] for r in study["models"][name]["branches"] if r["status"] != "excluded"]
        for name in (left, right)
    ]
    check(len(choices[0]) * len(choices[1]) <= 1024, "Слишком много пар ветвей")
    conflicts = []
    uncertain = False
    for i, j in product(*choices):
        rows = joint(p, left, right, i, j, keys)
        inner = joint(p, left, right, i, j, keys, True)
        item = classify(rows, inner)
        if item["status"] == "compatible":
            return {
                "status": "overlap",
                "indices": [i, j],
                "point": item["point"],
                "readings": common(p, left, right, item["point"], keys),
            }
        if item["status"] == "unresolved":
            uncertain = True
        else:
            conflicts.append(
                {"indices": [i, j], "conflict": item["conflict"], "product": item["product"]}
            )
    return {"status": "unresolved"} if uncertain else {"status": "separated", "branches": conflicts}


def design(p, study):
    pool = study["minimal"]
    if not p.points or p.budget == 0:
        return {"selected": [], "pairs": {}, "separated": 0, "trials": []}
    check(len(pool) <= 10, "Слишком много альтернатив для сравнения")
    pairs = list(combinations(pool, 2))
    best = None
    trials = []
    results = {}
    for cost, keys in plans(p, tuple(p.points)):
        result = {"|".join(pair): compare(p, study, *pair, keys) for pair in pairs}
        counts = {
            k: sum(item["status"] == k for item in result.values())
            for k in ("separated", "overlap", "unresolved")
        }
        rank = (-counts["separated"], cost, len(keys), keys)
        if best is None or rank < best:
            best = rank
            results = result
        trials.append({"points": list(keys), "cost": cost, **counts})
    return {"selected": list(best[-1]), "pairs": results, "separated": -best[0], "trials": trials}


def study(spec):
    p = read(spec)
    train = analyze(p, False)
    plan = design(p, train)
    r = {
        "format": "physics-cas/optics/1",
        "input": spec,
        "observations": [[t.pack() for t in row] for row in p.cases],
        "training": train,
        "plan": plan,
    }
    if p.discovery is not None:
        r["discovery"] = p.discovery
    if p.opened:
        check(sorted(p.opened) == plan["selected"], "Откройте ровно выбранные пробы")
        r["validation"] = analyze(p, True)
    return r


def audit(r):
    fresh = study(r["input"])
    check(lab.encode(fresh) == lab.encode(r), "Не воспроизводится отчёт optics")
    return fresh


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, values):
    check(isinstance(values, dict) and set(values) == {"opened"} and "opened" not in r["input"])
    p = read(r["input"] | values)
    check(sorted(p.opened) == r["plan"]["selected"], "Откройте ровно выбранные пробы")
    return r | {"input": r["input"] | values, "validation": analyze(p, True)}


def export(r, settings):
    from .optics_field import fields

    p = read(r["input"])
    return fields(p, r.get("validation", r["training"]), cases(p, bool(p.opened)), settings)


def summary(r):
    if "discovery" in r:
        print("Проверено направлений •", r["discovery"]["directions"])
        for name, c in r["discovery"]["candidates"].items():
            print(name, "•", c)
        if ext := r["discovery"].get("rigidity"):
            print(
                "Необходимое направление при модуле показателей до", ext["through"], "•", ext["ray"]
            )
            if "rival" in ext:
                print("Совместимая альтернатива •", ext["rival"]["exponents"])
    for step in ("training", "validation"):
        if step not in r:
            continue
        print(step, "•", *(name + "=" + m["status"] for name, m in r[step]["models"].items()))
        print("Минимум среди не исключённых •", *(r[step]["minimal"] or ["нет"]))
        if step == "training":
            print(
                "План •",
                *(r["plan"]["selected"] or ["пусто"]),
                "• разделено пар",
                r["plan"]["separated"],
            )


def main(argv):
    from . import optics_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "optics",
        "Проверка общей геометрии полей",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=optics_lean,
    )
