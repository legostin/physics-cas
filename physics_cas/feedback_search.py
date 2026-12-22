"""Research protocol for directed coupling graphs and source interventions."""

from copy import deepcopy
from fractions import Fraction as Q

from . import lab
from .feedback_echo import analyze
from .feedback_graphs import fit, graph, projection, symmetric
from .feedback_models import check, read, unit
from .feedback_modes import modes
from .feedback_plan import design
from .feedback_time import bound

FORMAT = "physics-cas/feedback/1"


def study(spec, saved=None):
    if isinstance(spec, dict) and spec.get("kind") == "echo":
        return {"format": FORMAT, "input": spec, "echo": analyze(spec)}
    p = read(spec)
    info = fit(p.data, p.ids, saved)
    result = {"format": FORMAT, "input": spec, "names": list(p.names), "fit": info}
    if "conflict" in info:
        return result

    def old(*keys):
        if saved is None:
            return None
        obj = saved
        for k in keys:
            obj = obj[k]
        check(isinstance(obj, dict))
        return obj

    result["entries"] = {
        name: projection(p.data, p.ids, unit(len(p.ids), j), old("entries", name))
        for j, name in enumerate(p.names)
    }
    result["modes"] = modes(p, result["entries"])
    result["graphs"] = [
        graph(p, mask, info, old("graphs", mask)) for mask in range(1 << len(p.edges))
    ]
    possible = [set(g["edges"]) for g in result["graphs"] if g["possible"]]
    check(possible)
    result["necessary"] = sorted(set.intersection(*possible))
    result["allowed"] = sorted(set.union(*possible))
    result["symmetric"] = {"fit": fit(symmetric(p), p.ids, old("symmetric"))}
    result["predictions"] = {
        q.name: projection(p.data, p.ids, q.row, old("predictions", q.name)) for q in p.probes
    }
    result["plan"] = design(p, old("plan") if p.probes else None)
    result["forecasts"] = [bound(p, f, result["entries"], info["point"]) for f in p.forecasts]
    return result


def audit(report):
    result = study(report["input"], report)
    check(lab.encode(report) == lab.encode(result), "Не подтверждены свидетельства feedback")
    return result


def observe(report, readings):
    spec = deepcopy(report["input"])
    if "echo" in report:
        check("spatial" in spec, "Нужны пространственные пробы")
        pending = {Q(r[0]): r for r in spec["spatial"]["samples"] if r[1:3] == ["?", "?"]}
        for line in readings:
            h, sep, values = line.partition("=")
            check(sep and Q(h) in pending and len(values.split(",")) == 2 and "?" not in values)
            pending.pop(Q(h))[1:3] = values.split(",")
        return study(spec)
    pending = {r[0]: r for r in spec.get("probes", [])}
    budget = spec.get("budget", 1)
    for line in readings:
        label, sep, val = line.partition("=")
        check(sep and label in pending, "Нужна доступная проба имя=значение")
        row = pending.pop(label)
        budget -= row[-1]
        check(budget >= 0, "Превышен бюджет")
        spec["data"].append([*row[:4], val, row[4]])
    spec["budget"] = budget
    spec["probes"] = list(pending.values())
    return study(spec)


def export(report):
    """Export the free flow only when every internal coefficient is known."""
    p = read(report["input"])
    n = len(p.fields)
    x = [f"x{i}" for i in range(n)]
    v = [f"v{i}" for i in range(n)]
    rates = []
    check("entries" in report, "Нет совместимой системы")
    for i in range(n):
        terms = []
        for j in range(n):
            a, b = report["entries"][p.names[p.index(i, j)]]["range"]
            check(a == b, "Матрица A определена не однозначно")
            terms.append(f"({-Q(a)})*x{j}")
        rates.append("+".join(terms))
    return {"kind": "flow", "variables": x + v, "rates": v + rates, "degree": 2}
