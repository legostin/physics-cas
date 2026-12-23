"""Find an interpretable shared index and test nonparametric response laws."""

import json
from dataclasses import replace
from fractions import Fraction as Q

from . import lab
from .contrast import Limit, dot
from .index_calibration import fit
from .index_fit import evaluate, solve
from .index_formula import compress
from .index_models import check, read

FORMAT = "physics-cas/index/1"


def threshold(p, support, rows, fit):
    """Exact extra lower/upper ratio relaxation for monotone responses.

    Multiplying upper ends by s is equivalent to widening both ends by
    sqrt(s) with one common rescaling of the unknown function.
    """
    by_name = {r.name: r for r in rows}
    s = Q(1)
    last = None
    for _ in range(512):
        if fit["status"] == "witness":
            return {"factor_squared": str(s), "limiting": last, "weights": fit["weights"]}
        last = fit["conflict"]
        gaps = [
            by_name[k[1]].lo / by_name[k[2]].hi for c in last if (k := c["source"])[0] == "pair"
        ]
        if not gaps:
            return {"factor_squared": None, "limiting": last}
        check(min(gaps) > s)
        s = min(gaps)
        fit = solve(p, support, "monotone", tuple(replace(r, hi=r.hi * s) for r in rows))
    raise Limit("Не завершён поиск границы для неубывающей функции")


def predict(p, shape, train):
    weights = tuple(Q(train["weights"][k]) for k in p.features)
    preds = {}
    for r in p.probes:
        gain = Q(train.get("gains_squared", {}).get(r.group, 1))
        knots = [tuple(map(Q, t)) for t in train["squared"]["joint" if p.calibration else r.group]]
        l, h = dot(weights, r.left), dot(weights, r.right)
        preds[r.name] = [str(evaluate(shape, knots, v) / gain) for v in (l, h)] if l > 0 else None
    return preds


def minimize(p, support, shape, rows, top):
    """Feasibility is monotone in a ratio ceiling, even with unknown gains."""
    key = p.minimize
    l, h = p.bounds[key]
    base = l
    out = {"ratio": key, "upper": str(h), "example": top}
    for step in range(p.rounds + 1):
        mid = (l + h) / 2 if step else l
        problem = replace(p, bounds=p.bounds | {key: (base, mid)})
        trial = fit(problem, support, shape, rows)
        if trial["status"] == "unresolved":
            return out | {"undecided": str(mid)}
        if trial["status"] == "witness":
            h = mid
            out.update(upper=str(h), example=trial)
            if h == base:
                break
        else:
            l = mid
            out.update(excluded_through=str(l), obstruction=trial)
    return out


def search(p, support, shape):
    train = fit(p, support, shape, p.train)
    out = {"support": list(support), "shape": shape, "training": train}
    if shape == "monotone" and not p.calibration:
        out["training_threshold"] = threshold(p, support, p.train, train)
    if train["status"] == "witness":
        predictions = predict(p, shape, train)
        out["forecast_squared"] = predictions
        if p.opened:
            failed = []
            for r in p.opened:
                v = predictions[r.name]
                if v is None or Q(v[1]) < r.lo**2 or Q(v[0]) > r.hi**2:
                    failed.append(r.name)
            out["missed"] = failed
    if p.opened and train["status"] != "excluded":
        out["joint"] = fit(p, support, shape, p.train + p.opened)
        if out.get("missed") == [] and out["joint"]["status"] == "unresolved":
            out["joint"] = train
    for phase, rows in (("training", p.train), ("joint", p.train + p.opened)):
        if out.get(phase, {}).get("status") == "witness":
            formula = compress(p, support, shape, rows, out[phase])
            if formula:
                out[phase + "_formula"] = formula
            if p.minimize:
                out[phase + "_minimum"] = minimize(p, support, shape, rows, out[phase])
    return out


def study(spec):
    p = read(spec)
    results = {}
    for support in p.supports():
        for shape in p.shapes:
            key = shape + "." + "+".join(support)
            results[key] = search(p, support, shape)
    out = {"format": FORMAT, "input": spec, "models": results}
    for phase in ("training", "joint") if p.opened else ("training",):
        passed = [k for k, v in results.items() if v.get(phase, {}).get("status") == "witness"]
        unknown = [k for k, v in results.items() if v.get(phase, {}).get("status") == "unresolved"]
        out[phase + "_unresolved"] = unknown
        out[phase] = passed
        out[phase + "_minimal"] = [
            k
            for k in passed
            if not any(
                results[q]["shape"] == results[k]["shape"]
                and set(results[q]["support"]) < set(results[k]["support"])
                for q in passed + unknown
            )
        ]
    if p.opened:
        out["frozen"] = [k for k, v in results.items() if v.get("missed") == []]
        check(set(out["frozen"]) <= set(out["joint"]))
    return out


def from_implicit(parent, data):
    from .implicit import prepare

    check(isinstance(data, dict) and set(data) <= {"shapes", "optional", "ratios"})
    problem, _ = prepare(parent["input"])
    check(not problem.opened, "Для передачи нужна стадия перед контролем")

    def convert(rows):
        return [[label, "series", *(b.show() for b in box)] for label, box in rows.items()]

    return study(
        data
        | {
            "features": list(problem.names[:-1]),
            "train": convert(problem.train),
            "probes": convert(problem.probes),
        }
    )


def observe(r, data):
    check(isinstance(data, dict) and set(data) == {"opened"} and "opened" not in r["input"])
    return study(r["input"] | data)


def audit(r):
    from .index_audit import check_report

    fresh = study(r["input"])
    check_report(fresh)
    check(lab.encode(fresh) == lab.encode(r), "Не воспроизводится отчёт index")
    return fresh


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Проверено", len(r["models"]), "· допускаются", len(r["training"]))
    print("Минимальные наборы при обучении", r["training_minimal"])
    for name, m in r["models"].items():
        for key in ("training_minimum", "joint_minimum"):
            if key in m:
                row = m[key]
                print(
                    name,
                    key,
                    row["ratio"],
                    "исключено до",
                    row.get("excluded_through"),
                    "пример при",
                    row["upper"],
                )
        if "training_threshold" in m:
            print(
                name, "· квадрат дополнительного допуска", m["training_threshold"]["factor_squared"]
            )
    print("Не решено", r["training_unresolved"])
    if "frozen" in r:
        print("Не решено после контроля", r["joint_unresolved"])
        print("Фиксированный прогноз", r["frozen"])
        print("Минимальные наборы при совместной подгонке", r["joint_minimal"])


def main(argv):
    from . import index_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "index",
        "Поиск источников для неизвестного закона отклика",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=index_lean,
    )
