"""Find the required tolerance, then predict without using the test readings."""

from fractions import Fraction as Q

from . import lab
from .profile_fit import Task
from .profile_models import check
from .profile_sources import compile_data

FORMAT = "physics-cas/profile/1"


def passed(item, extra):
    return item["value"] is not None and Q(item["value"]) <= extra


def model(p, shape, saved=None, *, details=True):
    def fit(rows, key):
        task = Task(p, shape, rows)
        old = None if saved is None else saved[key]
        check(saved is None or isinstance(old, dict))
        return task.calculate(old, details=details)

    train = fit(p.data, "train")
    active = passed(train, p.extra)
    known = tuple(r for r in p.tests if r.y is not None)
    predictions = []
    if active:
        for i, r in enumerate(p.tests):
            limits = []
            for j, sign in enumerate((-1, 1)):
                task = Task(p, shape, p.data, r, sign)
                if task.open and sign > 0:
                    limits.append(None)
                    continue
                old = None if saved is None else saved["predictions"][i]["limits"][j]
                check(saved is None or isinstance(old, dict))
                edge = task.calculate(old, details=details)
                check(edge["value"] is not None)
                limits.append(edge)
            l = Q(limits[0]["value"])
            h = None if limits[1] is None else Q(limits[1]["value"])
            check(h is None or h >= l)
            observed = ok = None
            if r.y is not None:
                a = r.y[0] - p.extra * r.weight
                b = r.y[1] + p.extra * r.weight
                observed = [str(a), str(b)]
                ok = l <= b and (h is None or a <= h)
            predictions.append(
                {
                    "name": r.name,
                    "limits": limits,
                    "range": [str(l), str(h) if h is not None else None],
                    "observed": observed,
                    "overlap": ok,
                }
            )
    joint = fit(p.data + known, "joint") if known else None
    if known and passed(joint, p.extra):
        check(active and all(row["overlap"] is not False for row in predictions))
    return {
        "train": train,
        "active": active,
        "predictions": predictions,
        "joint": joint,
        "compatible": passed(joint, p.extra) if known else None,
    }


def study(spec, saved=None):
    p, sources = compile_data(spec, saved)
    models = {}
    for s in p.shapes:
        key = str(s)
        old = None if saved is None else saved["models"][key]
        check(saved is None or isinstance(old, dict))
        models[key] = model(p, s, old)
    return {"format": FORMAT, "input": spec, "sources": sources, "models": models}


def audit(report):
    result = study(report["input"], report)
    check(lab.encode(result) == lab.encode(report), "Свидетельства не подтверждают отчёт profile")
    return result
