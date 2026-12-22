"""Passive observations, exact recurrence obstructions and frozen predictions."""

from copy import deepcopy
from fractions import Fraction as Q
from itertools import permutations

from . import lab
from .passive_lift import expand
from .passive_models import check, read
from .passive_rank import scan
from .passive_system import coupling, model_fit, old
from .passive_wave import wave

FORMAT = "physics-cas/passive/1"


def study(spec, saved=None):
    lift, p = expand(spec, read(spec))
    rank = scan(p, old(saved, "rank"))
    fitted = wave(p, old(saved, "wave") if p.sinusoid else None)
    if fitted:
        for t in rank["trials"]:
            if len(t["shifts"]) >= 3 and "lower" in t:
                check(Q(t["lower"]) <= Q(fitted["upper"]))
    models = {m.name: model_fit(p, m, old(saved, "models", m.name)) for m in p.models}
    maps = [v for a, b in permutations(p.models, 2) if (v := coupling(p, a, b)) is not None]
    return {
        "format": FORMAT,
        "input": spec,
        "rank": rank,
        "wave": fitted,
        "models": models,
        "lift": lift,
        "maps": maps,
    }


def audit(report):
    result = study(report["input"], report)
    check(lab.encode(result) == lab.encode(report), "Не подтверждено свидетельство passive")
    return result


def observe(report, readings):
    spec = deepcopy(report["input"])
    pending = {r[0]: r for r in spec.get("tests", []) if r[-1] == "?"}
    for line in readings:
        name, sep, value = line.partition("=")
        check(sep and name in pending and value != "?", "Нужно скрытое показание имя=значение")
        pending.pop(name)[-1] = value
    result = study(spec)
    check(report["rank"] == result["rank"])
    if report["wave"]:
        check(report["wave"]["parameters"] == result["wave"]["parameters"])
    for k, m in result["models"].items():
        before = report["models"][k]
        check(before["training"] == m["training"])
        for name, v in m.get("predictions", {}).items():
            check(before["predictions"][name]["range"] == v["range"])
    return result
