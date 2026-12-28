"""Search half-period images of a whole family for opposite force predictions."""

import json
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product

from . import lab, segment, virial
from .evolve_model import compile_model
from .levels_models import number
from .mixing_bounds import rows
from .mixing_cover import check
from .saddle_bounds import evaluate
from .saddle_modes import chart, enumerate_modes, symmetry
from .virial_model import estimates

FORMAT = "physics-cas/saddle/1"


def bounds(model, trial, response):
    x, y = map(Q, trial["guard"]["tube"])
    g = estimates(model, model, model, Q(1), x, y)
    # The virial identity uses absolute V. At a nonzero origin, the
    # remainder must also cover the constant 2 V(center).
    offset = Q(trial["height"][1])
    g["curvature"] = str(Q(g["curvature"]) + offset)
    return g | {"response": str(response), "energy": str(model.budget.hi)}


def pair(a, b, table, sign, coeff, kind):
    common = [
        max(Q(v["clock"]["level"][0]) for v in (a, b)),
        min(Q(v["clock"]["level"][1]) for v in (a, b)),
    ]
    if common[0] > common[1]:
        return None
    joint = {
        k: str(max(Q(u["bounds"][k]) for u in (a, b)))
        for k in ("curvature", "loss", "variation", "product", "clock", "response", "energy")
    }
    plan = virial.search(table, joint, sign, coeff, kind, None)
    if not plan["forced"]:
        return None
    record = plan["strongest"][0]
    identical = a["symmetry"] == b["symmetry"] == "exact"
    # Compare to the same *periodic* readout of the common reference.
    # The error of replacing sine by its argument never enters this difference.
    diff = 0 if identical else sum(Q(v["guard"]["motion_error"]) for v in (a, b))
    return {
        "level": list(map(str, common)),
        "bounds": joint,
        "plan": plan,
        "connected": a["connected"] and b["connected"],
        "same_clock": identical,
        "difference": str(diff),
        "signs": [v["orientation"] * record["sign"] for v in (a, b)],
    }


def action(witness, table, spec):
    limits = virial.opening(spec, table)
    row = witness["plan"]["strongest"][0]
    keys = row["rows"]
    check(all(i in limits for i in keys), "Нужны три строки выбранного контраста")
    lo, hi = map(Q, row["weight"])
    scope = {}
    for name, side in zip(witness["charts"], witness["signs"], strict=True):
        cap = virial.ceiling(limits, keys, lo, hi, side)
        scope[name] = {"ceiling": str(cap), "excluded": cap < Q(row["minimum"])}
    return scope


def study(spec):
    base = {"source", "charges", "data", "exposure", "padding"}
    check(isinstance(spec, dict) and base <= spec.keys() <= base | {"response", "D", "readings"})
    pad = number(spec["padding"])
    check(pad > 0 and spec["exposure"] in ("same", "centroid"))
    parent = segment.study(spec["source"])
    check("guard" in parent, "Нужна одна линия начальных состояний")
    src = parent["input"]["source"]["potential"]
    model = compile_model(src)
    support = enumerate_modes(src, model)
    table = rows(spec["data"])
    check(len(table) <= 256 and {v.side for v in table} == {-1, 1})
    check(all(abs(v.t) + v.width <= Q(parent["horizon"]) for v in table))
    if "finite" in src:
        check({"response", "D"} <= spec.keys())
        d, R = number(spec["D"]), number(spec["response"])
        check(R > 0)
    else:
        check(not {"response", "D"} & spec.keys())
        d, R = map(Q, (model.details["D"], model.details["response"]))
    _, sign, coeff = virial.charges({"charges": spec["charges"], "D": [str(d), str(d)]})
    common = {k: parent[k] for k in ("endpoints", "horizon", "chord_error", "potential")}
    trials = {}
    for key in product(range(2), repeat=2):
        c = chart(model, support, key)
        t = c.record() | {"symmetry": symmetry(support, c)}
        if c.height.lo > model.budget.hi:
            # This excludes the center, not every state near the center.
            t["status"] = "center_above"
        else:
            t |= evaluate(parent, model, c, table, pad)
            if t["status"] == "covered":
                t["bounds"] = bounds(model, t, R)
        trials[f"s{key[0]}{key[1]}"] = t
    result = {
        "format": FORMAT,
        "input": spec,
        "charges": coeff,
        "direction": sign,
        "trials": trials,
        "common": common,
        "support": {
            "count": len(support.weights),
            "tail": str(support.tail),
            "tail2": str(support.tail2),
        },
    }
    choices = []
    for i, j in combinations([k for k, t in trials.items() if t["status"] == "covered"], 2):
        a, b = trials[i], trials[j]
        if a["orientation"] == b["orientation"]:
            continue
        candidate = pair(a, b, table, sign, coeff, spec["exposure"])
        if candidate:
            choices.append(candidate | {"charts": [i, j]})
    result["pairs"] = len(choices)
    if not choices:
        check("readings" not in spec)
        return result | {"status": "unresolved"}
    winner = max(
        choices,
        key=lambda a: (a["connected"], a["same_clock"], Q(a["plan"]["strongest"][0]["minimum"])),
    )
    result["witness"] = winner
    status = "ambiguous"
    if "readings" in spec:
        outcome = action(winner, table, spec)
        result["opening"] = outcome
        rejected = sum(x["excluded"] for x in outcome.values())
        status = ("unresolved", "pruned", "both_excluded")[rejected]
    return result | {"status": status}


def generate(parent, request):
    check(
        parent.get("format") == segment.FORMAT
        and "guard" in parent
        and isinstance(request, dict)
        and "source" not in request
    )
    return study(request | {"source": parent["input"]})


def observe(report, extra):
    check(
        report.get("format") == FORMAT
        and report["status"] == "ambiguous"
        and isinstance(extra, dict)
        and extra.keys() == {"readings"}
        and "readings" not in report["input"]
    )
    return study(report["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не подтверждается сравнение окрестностей")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(z):
    def short(x, rounding):
        v = Q(x)
        with localcontext() as ctx:
            ctx.prec, ctx.rounding = 8, rounding
            return str(Decimal(v.numerator) / Decimal(v.denominator))

    print("Итог", z["status"])
    for k, w in z["trials"].items():
        print(k, w["inertia"], w["status"], w["symmetry"])
    if "witness" in z:
        w = z["witness"]
        row = w["plan"]["strongest"][0]
        print("Тройка", *row["rows"])
        print("Связность подтверждена" if w["connected"] else "Связность не установлена")
        print("Модуль контраста от", short(row["minimum"], ROUND_FLOOR))
        print(
            "Одинаковые часы по симметрии"
            if w["same_clock"]
            else "Расхождение часов до " + short(w["difference"], ROUND_CEILING)
        )
        for k, v in zip(w["charts"], w["signs"], strict=True):
            excluded = z.get("opening", {}).get(k, {}).get("excluded", False)
            print(k, "знак", v, "исключено" if excluded else "")


def main(argv):
    from . import saddle_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "saddle",
        "Поиск противоположных прогнозов при полуоборотах",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=saddle_lean,
    )
