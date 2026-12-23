"""Search both sides of sparse polynomial laws and freeze predictions before opening controls."""

import json

from . import implicit_search as solver
from . import lab
from .enclose_family import Band
from .implicit_models import check, read

FORMAT = "physics-cas/implicit/1"


def prepare(spec):
    check(isinstance(spec, dict))
    if "limits" in spec:
        check("tube" not in spec)
        spec = {k: v for k, v in spec.items() if k != "limits"}
    if "tube" in spec:
        from .implicit_tube import compile_inputs

        data, geometry = compile_inputs(spec)
        return read(data), geometry
    return read(spec), None


def plan(p, models):
    """Worst number of structures at a common exact response, within the window."""
    scores = {}
    for label in p.probes:
        events = []
        for m in models.values():
            for raw in m["predictions"][label]["family"]:
                r = Band.parse(raw)
                events.extend([(r.lo, 1), (r.hi, -1)])
        count = worst = 0
        for _, inc in sorted(events, key=lambda v: (v[0], -v[1])):
            count += inc
            worst = max(count, worst)
        scores[label] = worst
    return {"worst": scores, "first": min(scores, key=lambda k: (scores[k], k), default=None)}


def study(spec):
    p, geometry = prepare(spec)
    counts, models = solver.search(p)
    result = {
        "format": FORMAT,
        "input": spec,
        "catalog": counts,
        "models": models,
        "plan": plan(p, models),
        "remaining": len(models),
    }
    if "limits" in spec:
        from .implicit_limits import analyze

        result["limits"] = analyze(p, spec["limits"])
    if geometry:
        from .implicit_tube import diagnose

        result["geometry"] = geometry
        result["mixture"] = diagnose(p, geometry, models)
    if p.opened:
        checks = {}
        for i, m in enumerate(p.library):
            if str(i) in models:
                f = solver.fit(m, list(p.train.values()), p.pieces)
                checks[str(i)] = solver.validate(f, p.train, p.opened, p.pieces)
        result["validation"] = {
            "models": checks,
            "joint": [k for k, v in checks.items() if v["joint"]["status"] != "excluded"],
            "frozen": [k for k, v in checks.items() if v["frozen"] == "witness"],
            "joint_only_exclusions": [
                k
                for k, v in checks.items()
                if v["joint"]["status"] == "excluded"
                and all(r["family"] == "witness" for r in v["rows"].values())
            ],
        }
    return result


def observe(r, data):
    check(isinstance(data, dict) and set(data) == {"opened"} and "opened" not in r["input"])
    return study(r["input"] | data)


def audit(r):
    fresh = study(r["input"])
    check(lab.encode(fresh) == lab.encode(r), "Не воспроизводится отчёт implicit")
    return fresh


def replay(path):
    return audit(json.loads(path.read_text()))


def from_tube(parent, data):
    check(isinstance(data, dict) and "tube" not in data and "opened" not in data)
    return study(data | {"tube": parent["input"]})


def summary(r):
    print("Структур проверено", sum(r["catalog"].values()), "· осталось", r["remaining"])
    for k, m in r["models"].items():
        print(k, m["law"], "·", m["training"]["status"])
    if r["plan"]["first"]:
        print("Первая проба ·", r["plan"]["first"])
    if "limits" in r:
        result = r["limits"].get("joint", r["limits"]["training"])
        print("Асимптотики ·", result["status"], "· пар показателей", len(result["models"]))
    if "mixture" in r:
        model = r["mixture"]
        print("Общий профиль ·", model["status"], model.get("point", {}))
        if "control" in model:
            print("Прогноз смеси ·", model["control"]["frozen"])
    if "validation" in r:
        v = r["validation"]
        print("Подтверждённые точки ·", v["frozen"], "· не исключённые семейства", v["joint"])


def main(argv):
    from . import implicit_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "implicit",
        "Поиск неявных законов по интервальным данным",
        study=study,
        audit=audit,
        observe=observe,
        replay=replay,
        summary=summary,
        proofs=implicit_lean,
    )
