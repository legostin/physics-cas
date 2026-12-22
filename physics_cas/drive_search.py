"""Exact pre-observation planning, inverse synthesis, and reopening a design."""

import json
import tomllib
from copy import deepcopy

from . import lab
from .drive_fit import fit, old, response
from .drive_inverse import recover
from .drive_models import check, read
from .drive_plan import classes, plan
from .drive_rank import visible

FORMAT = "physics-cas/drive/1"


def study(spec, saved=None):
    p = read(spec)
    extent = max([p.samples] + [4 * m.mass.rows - 1 for m in p.models])
    moments = {m.name: m.moments(extent) for m in p.models}
    blocks = {
        m.name: {d.label: response(p, moments[m.name], d) for d in p.devices} for m in p.models
    }
    cl = classes(p, moments)
    possible = len(cl["representatives"]) >= 2 and p.budget and p.plans()
    design = plan(p, blocks, cl["representatives"], old(saved, "plan") if possible else None)
    results = {
        m.name: fit(p, blocks, m.name, old(saved, "fits", m.name)) for m in p.models if p.data
    }
    rank = visible(
        p,
        old(saved, "visible")
        if any(d.direction and d.label in p.data for d in p.devices)
        else None,
    )
    inverse = recover(p, old(saved, "inverse"))
    return {
        "format": FORMAT,
        "input": spec,
        "equivalence": cl,
        "plan": design,
        "fits": results,
        "visible": rank,
        "inverse": inverse,
    }


def audit(report):
    result = study(report["input"], report)
    check(lab.encode(report) == lab.encode(result), "Не подтверждено свидетельство drive")
    return result


def design_input(report, template, source=None):
    """Start a new campaign with the synthesized actions, not the original observations."""
    available = report["inverse"]
    if source is None:
        check(len(available) == 1, "Выберите группу запуска через --group")
        source = next(iter(available))
    check(source in available and template.get("channels") == report["input"]["channels"])
    check("data" not in template, "План нового опыта не должен содержать его результаты")
    models = [r["model"] for r in available[source].get("actions", []) if r["fit"]["compatible"]]
    check(models, "Не восстановлено совместимых моделей")
    spec = template | {"models": template.get("models", []) + models}
    read(spec)
    return spec


def serialize(spec):
    def literal(x):
        if isinstance(x, dict):
            return "{" + ", ".join(json.dumps(k) + " = " + literal(v) for k, v in x.items()) + "}"
        if isinstance(x, list):
            return "[" + ", ".join(map(literal, x)) + "]"
        return json.dumps(x)

    text = "".join(k + " = " + literal(v) + "\n" for k, v in sorted(spec.items()))
    check(tomllib.loads(text) == spec)
    return text


def observe(report, values):
    spec = deepcopy(report["input"])
    observed = spec.setdefault("data", {})
    check(
        isinstance(values, dict) and values and not set(values) & set(observed),
        "Укажите новые измерения",
    )
    observed.update(values)
    result = study(spec)
    check(report["plan"] == result["plan"])
    return result
