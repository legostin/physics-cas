"""Channels shared with exchange, plus transfer of an entire fixed-normal revise optimum."""

import re
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod

import sympy as sp

from .bands import Band
from .contrast import dot
from .exchange import _reading
from .expressions import Expressions, symbols
from .implicit_models import monomials
from .materials import compile_materials
from .responses import Reading


def check(ok, msg="Проверьте постановку задачи coherence"):
    if not ok:
        raise ValueError(msg)


@dataclass(frozen=True)
class Problem:
    channels: tuple
    observations: dict
    probes: dict
    targets: dict
    costs: dict
    budget: int
    scales: dict


def number(v):
    if isinstance(v, str) and re.fullmatch(
        r"-?[0-9]{1,1024}(?:/[1-9][0-9]{0,1023}|\.[0-9]{1,1024})?", v
    ):
        return sp.Rational(Q(v))
    return Expressions(()).parse(v)


def bounds(raw):
    check(isinstance(raw, list) and len(raw) == 2)
    a, b = map(number, raw)
    check(a <= b)
    return a, b


def parse(spec):
    required = {"channels", "observations", "targets"}
    check(
        isinstance(spec, dict)
        and required
        <= spec.keys()
        <= required | {"materials", "probes", "budget", "tested", "labels", "scales"}
    )
    names = spec["channels"]
    check(1 <= len(symbols(names)) <= 24)
    if "labels" in spec:
        labels = spec["labels"]
        check(
            isinstance(labels, dict)
            and labels.keys() == set(names)
            and all(isinstance(v, str) and len(v) <= 256 for v in labels.values())
        )
    materials = compile_materials(spec["materials"], names) if "materials" in spec else {}
    used = set()
    costs = {}

    def read(key, lo, hi):
        group = spec.get(key, {})
        check(isinstance(group, dict) and lo <= len(group) <= hi)
        result = {}
        for name, raw in sorted(group.items()):
            check(name not in used and isinstance(raw, dict))
            used.add(name)
            item = raw.copy()
            if key == "probes":
                c = item.pop("cost", 1)
                check(type(c) is int and 1 <= c <= 10000)
                costs[name] = c
            check("omit" not in item and ("band" in item) == (key == "observations"))
            b = bounds(item.pop("band")) if "band" in item else (sp.S.Zero, sp.S.Zero)
            if key == "probes":
                width = number(item.pop("error", None))
                check(width >= 0)
                b = (-width, width)
            if set(item) == {"source", "response"}:
                symbols([name])
                symbols([item["source"]])
                raw = item["response"]
                check(isinstance(raw, dict) and raw and raw.keys() <= set(names))
                row = tuple(number(raw.get(c, "0")) for c in names)
            else:
                row = _reading(name, item, names, forecast=True, materials=materials).band.row
            result[name] = Reading(name, item["source"], Band(row, *b))
        return result

    obs = read("observations", 1, 24)
    probes = read("probes", 0, 10)
    targets = read("targets", 1, 8)
    tested = spec.get("tested", {})
    check(isinstance(tested, dict) and tested.keys() <= targets.keys())
    for v in tested.values():
        bounds(v)
    budget = spec.get("budget", sum(costs.values()))
    check(type(budget) is int and 0 <= budget <= 100000)
    check(len({r.source for group in (obs, probes, targets) for r in group.values()}) <= 6)
    raw_scales = spec.get("scales", {k: "1" for k in targets})
    check(isinstance(raw_scales, dict) and raw_scales.keys() == targets.keys())
    scales = {k: Q(number(v)) for k, v in raw_scales.items()}
    check(min(scales.values()) > 0 and len(obs) + len(probes) <= 24)
    return Problem(tuple(names), obs, probes, targets, costs, budget, scales)


def project(row, normal, section):
    weights = [dot(tuple(map(Q, col)), normal) for col in row.frame]
    indices = () if section is None else section.indices
    rest = [
        (w, a, e)
        for j, (w, (a, e)) in enumerate(zip(weights, row.values, strict=True))
        if j not in indices
    ]
    mean = sum((w * a for w, a, _ in rest), Q(0))
    noise = sum((abs(w) * e for w, _, e in rest), Q(0))
    shifts = (
        [dot([weights[i] for i in indices], point) for point in section.points]
        if indices
        else [Q(0)]
    )
    return mean - noise + min(shifts), mean + noise + max(shifts)


def from_revise(parent, cfg):
    """No sparse support assumption. Reconstruct all admissible corrections for a fixed normal."""
    from . import revise, revise_models

    check(parent["format"] == revise.FORMAT and parent["status"] in ("revised", "unchanged"))
    check(
        isinstance(cfg, dict)
        and {"key", "targets"} <= cfg.keys() <= {"key", "targets", "probes", "states", "budget"}
    )
    key = cfg["key"]
    p = revise_models.parse(parent["input"])
    m = parent["results"][key]
    layer = m["layers"][m["chosen"]]
    n = p.source.n
    normals = {tuple(b["point"][:n]) for b in layer["branches"] if "point" in b}
    check(
        len(normals) == 1
        and all(not any(map(Q, d[:n])) for face in m["sparse"]["directions"] for d in face),
        "Для переноса нужна одна фиксированная нормаль на всём оптимуме",
    )
    u = tuple(map(Q, next(iter(normals))))
    t = Q(layer["minimum"])
    data = parent["input"]
    extra = cfg.get("states", {})
    check(isinstance(extra, dict) and not extra.keys() & data["states"].keys() and len(extra) <= 24)
    symbols(list(extra))
    features = data["features"]
    states = {
        k: revise_models.vector(v, len(features)) for k, v in (data["states"] | extra).items()
    }
    powers = sorted(
        (v for v in monomials(len(features), p.degree) if any(v)),
        key=lambda v: (sum(v), tuple(-i for i in v)),
    )
    check(len(powers) <= 120)
    library = {f"term{i}": v for i, v in enumerate(powers)}
    names = {k: revise_models.label(features, v) for k, v in library.items()}

    def channel(pair):
        a, b = revise_models.edge(pair, states)

        def evaluate(pt, v):
            return prod(x**j for x, j in zip(pt, v, strict=True))

        return {
            "source": "law",
            "response": {k: str(evaluate(b, v) - evaluate(a, v)) for k, v in library.items()},
        }

    obs = {}
    for i, r in enumerate(p.source.rows):
        lo, hi = project(r, u, p.sections.get(r.name))
        x = p.source.effects[key][i][0]
        width = t * abs(x)
        band = [max(-width, lo - x), min(width, hi - x)]
        check(band[0] <= band[1])
        obs[r.name] = channel(data["edges"][r.name]) | {"band": list(map(str, band))}
    out = {"observations": obs, "targets": {}, "probes": {}}
    for kind in ("targets", "probes"):
        check(isinstance(cfg.get(kind, {}), dict))
        for name, value in cfg.get(kind, {}).items():
            if kind == "targets":
                out[kind][name] = channel(value)
            else:
                check(isinstance(value, list) and len(value) == 3)
                out[kind][name] = channel(value[0]) | {"cost": value[1], "error": value[2]}
    used = [
        k
        for k in library
        if any(Q(r["response"][k]) for group in out.values() for r in group.values())
    ]
    check(1 <= len(used) <= 24)
    for group in out.values():
        for r in group.values():
            r["response"] = {k: r["response"][k] for k in used}
    if "budget" in cfg:
        out["budget"] = cfg["budget"]
    return out | {"channels": used, "labels": {k: names[k] for k in used}}
