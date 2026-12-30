"""Deformations of the cubic torus seen through a single periodic energy."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from math import ceil, floor

from . import lab, twins
from .casimir_shells import check, prefactor, relative
from .deform_bounds import coefficient, leading, theorem
from .deform_precision import precision
from .deform_search import compare, measure, recover
from .levels_models import number
from .radiative import interval
from .twins_sign import odd_factor

FORMAT = "physics-cas/deform/1"


def local(n, m):
    c = coefficient(n, m)
    out = {"coefficient": c, "status": "signed"}
    if m % 2 and m >= 3:
        # The homogeneous limit of the divided difference in study 102.
        raw = interval(c["ratio"]).scale(leading(n, m))
        a = relative((prefactor(n) * raw).scale(-odd_factor(m, m)))
        check(a.lo * a.hi > 0)
        out["odd_ring"] = {"value": a.record(), "sign": 1 if a.lo > 0 else -1}
    return out


def study(s):
    check(isinstance(s, dict) and isinstance(s.get("mode"), str))
    mode = s["mode"]
    fields = s.keys() - {"mode"}
    if mode == "theorem":
        check(not fields)
        r = theorem() | {"status": "bounded"}
    elif mode == "coefficient":
        check(fields == {"dimension", "order"})
        r = local(s["dimension"], s["order"])
    elif mode == "compare":
        check(fields == {"left", "right", "through"})
        r = compare(s["left"], s["right"], s["through"])
    elif mode == "precision":
        check(fields == {"dimension", "fields", "epsilon"})
        r = precision(s["dimension"], s["fields"], s["epsilon"])
    elif mode == "measure":
        check(fields == {"values", "grid", "cut", "through"})
        r = measure(s["values"], s["grid"], s["cut"], s["through"])
    else:
        check(mode == "recover" and fields == {"dimension", "grid", "ratios", "cut", "show"})
        r = recover(s["dimension"], s["grid"], s["ratios"], s["cut"], show=s["show"])
    return {"format": FORMAT, "input": deepcopy(s)} | deepcopy(r)


def generate(z, extra):
    check(isinstance(z, dict) and isinstance(extra, dict))
    if z.get("format") == twins.FORMAT:
        check(extra == {"mode": "coefficient"})
        law = twins.audit(z)["law"]
        return study(extra | {"dimension": law["n"], "order": law["m"]})
    parent = audit(z)
    check(parent["status"] == "predicted")
    check(
        extra.keys() == {"mode", "through", "resolution", "cut", "show"}
        and extra["mode"] == "recover"
    )
    m = extra["through"]
    step = number(extra["resolution"])
    check(type(m) is int and 1 <= m <= len(parent["ratios"]) and step > 0)
    readings = []
    for a, b in parent["ratios"][:m]:
        readings.append([str(step * floor(Q(a) / step)), str(step * ceil(Q(b) / step))])
    # Do not pass the planted velocities (or their power sums) to the inverse.
    return study(
        {
            "mode": "recover",
            "dimension": parent["n"],
            "grid": parent["input"]["grid"],
            "ratios": readings,
            "cut": extra["cut"],
            "show": extra["show"],
        }
    )


def observe(z, extra):
    check(z.get("format") == FORMAT and isinstance(extra, dict) and extra and "mode" not in extra)
    return study(z["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Линейная деформация", r["status"])
    if "finite" in r:
        print(
            "Конечная проверка от 2 до 24, далее индукция. Относительный коэффициент", *r["ratio"]
        )
    elif "coefficient" in r:
        c = r["coefficient"]
        print("Размерность", c["n"], "порядок", c["m"], "знак", c["sign"])
        if "axis" in r:
            print("Различающее направление", *r["axis"])
        if "odd_ring" in r:
            print("Знак для нечётного многоугольника в пределе", r["odd_ring"]["sign"])
    elif "history" in r:
        print("Вариантов", r["total"], "осталось по шагам", *[v["remaining"] for v in r["history"]])
        print("Все интервалы внутри данных", r["inside"])
        for row in r["sample"][:4]:
            print(row["values"], "с общим знаменателем", r["input"]["grid"])
    elif "example_scale" in r:
        print("Границы на худшую неоднозначность", r["lower"], r["upper"])
    elif "ratios" in r:
        print("Порядков", len(r["ratios"]))


def main(argv):
    from . import deform_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "deform",
        "Восстановить линейные изменения радиусов по производным энергии башни",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=deform_lean,
    )
