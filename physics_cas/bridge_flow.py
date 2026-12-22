"""Search in the inferred central coupling and pull back the resulting integrals."""

import json
import re

from . import lab
from .bridge_models import check, read


def serialize(data):
    return "".join(f"{key} = {json.dumps(value)}\n" for key, value in data.items())


def export(result, index, names, circular=False):
    p = read(result["input"])
    check(0 <= index < len(result["laws"]), "Выберите допустимую гипотезу")
    check(names and len(set(names)) == len(names))
    law = result["laws"][index]
    check(
        law["power"] == (2 if circular else 1),
        "Проверьте степень отклика для выбранной интерпретации",
    )
    params = {}
    terms = []
    for name in names:
        d = next((d for d in p.domains if d.name == name), None)
        check(d is not None and all(len(r.axis) == 1 for r in d.train))
        check(not circular or all(r.y[0] >= 0 for r in d.train))
        for symbol, dim in zip(d.variables, d.units, strict=True):
            check(
                symbol not in ("x", "y", "vx", "vy") and params.get(symbol, dim) == dim,
                "Проверьте общие имена и координаты",
            )
            params[symbol] = dim
        terms.append("(" + law["maps"][name]["expression"] + ")")
    # At this boundary the caller assumes central motion and, for several
    # named domains, superposition with unit weights.
    mu = "(" + law["point"] + ")*(" + "+".join(terms) + ")"
    n = law["exponent"] - (2 if circular else 1)
    abstract = {
        "kind": "flow",
        "variables": ["x", "y", "vx", "vy"],
        "parameters": ["mu"],
        "radius": ["x", "y"],
        "rates": ["vx", "vy", f"-mu*x*r^({n})", f"-mu*y*r^({n})"],
        "degree": 3,
        "extra": ["1/r", "x/r", "y/r"],
    }
    model = lab.experiment(abstract)
    check(model.report["status"] == "SYMBOLIC")
    invariants = model.report["search"]["invariants"]
    check(invariants, "Нет найденных интегралов для переноса")

    def replace(s):
        return re.sub(r"\bmu\b", "(" + mu + ")", s)

    concrete = abstract | {
        "parameters": list(params),
        "rates": list(map(replace, abstract["rates"])),
        "degree": 0,
        "extra": list(map(replace, invariants)),
    }
    flow, _, _, _, extra, _ = lab.model(concrete, {})
    check(
        all(flow.state.zero(flow.derivative(f)) for f in extra), "Не пройдена обратная подстановка"
    )
    return serialize(abstract), serialize(concrete)
