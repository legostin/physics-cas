"""Synthesize two actions from gravity and choose an optical test on a new background."""

import json
from fractions import Fraction as Q

from . import cone, lab, shape_fit
from .bridge_models import num
from .enclose_family import Band
from .tube_models import (
    SECTORS,
    B,
    T,
    action,
    admissibility,
    alternative,
    chart,
    check,
    compile_rows,
    forecast,
    profile,
)
from .waves_models import labels


def menu(points):
    check(1 <= len(labels(points)) <= 20)
    for name in sorted(points):
        spec = points[name]
        check(isinstance(spec, list) and len(spec) == 3)
        q, r, noise = map(num, spec)
        check(q > 0 and r > 0 and noise >= 1)
        yield name, q, r, noise


def design(points, box, witness):
    trials = {}
    rank = []
    for key, q, r, noise in menu(points):
        predictions = forecast(box, q, r)
        if not predictions:
            trials[key] = {"status": "unresolved"}
            continue
        a, b = sorted((Band.parse(predictions[k]) for k in SECTORS), key=lambda z: z.lo)
        gap = b.lo / (a.hi * noise**2)
        trials[key] = {
            "outer": predictions,
            "point": forecast(witness, q, r),
            "gap": str(gap),
            "status": "separated" if gap > 1 else "unresolved",
        }
        rank.append((-gap, key))
    return {"selected": min(rank)[1] if rank else None, "trials": trials}


def validate(spec, plan, f):
    """Use only the product of two admittances. Unknown positive axis ratio."""
    from . import optics, tube_mix
    from .products import Log

    raw = spec["opened"]
    key = plan["selected"]
    check(key and isinstance(raw, dict) and set(raw) == {key}, "Откройте ровно выбранную пробу")
    measured = raw[key]
    check(isinstance(measured, dict) and set(measured) == {"Yxy", "Yxz"})
    noise = num(spec["points"][key][2])
    data = {}
    for name in sorted(measured):
        v = num(measured[name])
        check(v > 0)
        data[name] = ["band", "cell." + name, [str(v / noise), str(v * noise)]]
    common = {"ex": 1, "ey": 1, "ez": 1, "mx": -1, "my": -1, "mz": -1}
    local = optics.study(
        {
            "states": ["cell"],
            "data": data,
            "drivers": {"common": common},
            "queries": {"H": "cell.Fey"},
        }
    )
    query = local["training"]["models"]["common"]["branches"][0]["queries"]["H"]
    # Squaring preserves order. Keep rational endpoints even for irrational H.
    limits = [(Log.parse(v) * 2).show() for v in query["range"]]
    check(all(d == 1 for _, d in limits))
    observed = Band(*(Q(a) for a, _ in limits))
    trial = plan["trials"][key]
    verdict = {}
    for name in SECTORS:
        outer = Band.parse(trial["outer"][name]).square()
        inner = Band.parse(trial["point"][name]).square()
        if not observed.meet(outer):
            verdict[name] = "excluded"
        elif observed.meet(inner):
            verdict[name] = "witness"
        else:
            verdict[name] = "unresolved"
    center = num(measured["Yxy"]) * num(measured["Yxz"])
    mixed = tube_mix.screen(trial, observed, center, f)
    return {"optics": local, "squared": observed.show(), "sectors": verdict, "mixture": mixed}


def study(spec):
    check(
        isinstance(spec, dict)
        and {"data", "points", "degree"}
        <= set(spec)
        <= {"data", "points", "degree", "opened", "alternative"}
    )
    degree = spec["degree"]
    data = spec["data"]
    check(type(degree) is int and 2 <= degree <= 4)
    check(isinstance(data, list) and 1 <= len(data) <= 24)
    check(type(spec.get("alternative", False)) is bool)
    list(menu(spec["points"]))
    result = {"format": "physics-cas/tube/1", "input": spec, "fits": {}}
    for d in range(2, degree + 1):
        try:
            fit = shape_fit.project(compile_rows(data, d))
        except cone.Unbounded:
            fit = {"status": "unbounded"}
        result["fits"][str(d)] = fit
    status = {"excluded": "excluded", "unbounded": "unresolved", "bounded": "bounded"}[
        fit["status"]
    ]
    if status == "bounded":
        box = tuple(map(Band.parse, fit["box"]))
        signs = admissibility(box)
        result["signs"] = signs
        status = signs["status"]
    if status != "certified":
        check("opened" not in spec, "Нет подтверждённого прогноза")
        return result | {"status": status}
    point = list(map(Q, fit["point"]))
    witness = tuple(Band(v, v) for v in point)
    f = profile(point)
    plan = design(spec["points"], box, witness)
    result.update(status=status, action=action(f), plan=plan)
    if spec.get("alternative") and plan["selected"]:
        nodes = {num(row[1]) for row in data}
        check(len(nodes) <= 4, "Для контрпримера используйте до четырёх разных узлов")
        y = Q(plan["trials"][plan["selected"]]["point"]["scalar"][0])
        result["alternative"] = alternative(f, nodes, y)
    if "opened" in spec:
        result["validation"] = validate(spec, plan, f)
    return result


def export(r, settings):
    check(
        r["status"] == "certified"
        and isinstance(settings, dict)
        and {"sector"} <= set(settings) <= {"sector", "extend"}
    )
    sector = settings["sector"]
    check(sector in SECTORS)
    degree = r["input"]["degree"]
    point = list(map(Q, r["fits"][str(degree)]["point"]))
    f = profile(point)
    extend = settings.get("extend", False)
    check(type(extend) is bool)
    if extend:
        # Lift the amplitude only when the witness has this exact shape.
        check((f - 1 - point[0] * T).expand() == 0, "Нет квадратичного симметричного представителя")
        f = 1 + B * T
    return chart(f, sector)


def audit(r):
    fresh = study(r["input"])
    check(lab.encode(fresh) == lab.encode(r), "Не воспроизводится отчёт tube")
    return fresh


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, values):
    check(isinstance(values, dict) and set(values) == {"opened"} and "opened" not in r["input"])
    return study(r["input"] | values)


def summary(r):
    print("tube ·", r["status"])
    if "action" in r:
        print("Представитель ·", r["action"]["f"])
        for name in SECTORS:
            print(name, "· H =", r["action"][name])
        print("Проба ·", r["plan"]["selected"])
    if "validation" in r:
        print("Контроль ·", r["validation"]["sectors"])
        m = r["validation"]["mixture"]
        print(
            "Смешанная модель ·",
            m["status"],
            "· доля E²",
            m.get("electric_fraction", m["electric_fraction_outer"]),
        )


def main(argv):
    from . import spectral_cli, tube_lean

    return spectral_cli.main(
        argv,
        "tube",
        "Синтез цилиндрической модели",
        study=study,
        audit=audit,
        replay=replay,
        observe=observe,
        summary=summary,
        proofs=tube_lean,
    )
