"""Exact inference and budgeted experimental design with shared calibration factors."""

import json
from decimal import Decimal, localcontext
from fractions import Fraction as Q

from . import lab
from .calibrate_design import search
from .calibrate_fit import active, forecast
from .calibrate_models import check, parse
from .calibrate_span import recover, shifts, uniform
from .coherence import updated
from .coherence_design import minimax
from .latent_fit import strings

FORMAT = "physics-cas/calibrate/1"


def study(spec, *, proof=None):
    p = parse(spec)
    log, cells = active(p, proof)
    out = {
        "format": FORMAT,
        "input": spec,
        "fit": log,
        "drivers": {k: strings(v) for k, v in p.drivers.items()},
        "rows": {k: strings(v) for k, v in p.rows.items()},
        "shifts": shifts(p, proof),
    }
    if not cells:
        return out | {"status": "incompatible"}
    out["forecasts"] = {k: forecast(p, cells, k, proof) for k in p.table.targets}
    design = search(p, cells, proof)
    out["design"] = design
    out["uniform"] = {
        key: {"bound": uniform(p, plan, proof), "recover": recover(p, plan, proof)}
        for key, plan in [("selected", design["selected"]["add"]), ("all", list(p.table.probes))]
    }
    if p.drivers:
        # A distinct objective. For each nominal target, search over all
        # product coefficients too. The zero-calibration slice is a lower
        # bound for any choice, attained by lifting its optimal estimator.
        menu = [
            {"add": plan["add"], "cost": plan["cost"], "predict": list(p.table.targets)}
            for plan in design["plans"]
        ]
        best = minimax(p.table, menu, None)
        chosen = best["selected"]["add"]
        out["alternative"] = {
            "add": chosen,
            "optimal": best["optimal"],
            "recover": recover(p, chosen, proof),
        }
    if tested := spec["table"].get("tested"):
        out["joint"], opened = active(p, proof, tested)
        return out | {"status": "retained" if opened else "refuted"}
    return out | {"status": "forecast"}


def observe(parent, data):
    check(parent["status"] == "forecast" and isinstance(data, dict) and len(data) == 1)
    spec = parent["input"]
    return study(spec | {"table": updated(spec["table"], data)})


def audit(report, *, proof=None):
    r = study(report["input"], proof=proof)
    check(lab.encode(r) == lab.encode(report), "Отчёт calibrate не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def display(x):
    if len(x) <= 18:
        return x
    v = Q(x)
    with localcontext() as ctx:
        ctx.prec = 9
        return "≈" + str(Decimal(v.numerator) / Decimal(v.denominator))


def interval(ends):
    a, b = ends
    left = "(-∞" if a is None else "[" + display(a)
    right = "+∞)" if b is None else display(b) + "]"
    return left + ", " + right


def summary(report):
    print("Статус", report["status"])
    if "design" not in report:
        return
    for k, t in report["forecasts"].items():
        print(k, " ∪ ".join(map(interval, t["ranges"])))
        if "blind" in report["uniform"]["all"]["bound"][k]:
            print("Нет общей гарантии для всех центров даже со всеми пробами", k)
    best = report["design"]["selected"]
    print("С учётом данных ограничено", best["finite"], "из", len(report["forecasts"]))
    if best["add"]:
        print("Добавить", ", ".join(best["add"]), "радиус", display(best["worst"]))
    alt = report.get("alternative")
    if alt and any("products" in v and not v["matches"] for v in alt["recover"].values()):
        print("Для измеримых комбинаций", ", ".join(alt["add"]) or "хватает имеющихся строк")
        for k, r in alt["recover"].items():
            if "products" in r:
                terms = [
                    display(w) + "·z(" + name + ")" for name, w in r["products"].items() if Q(w)
                ]
                print(
                    k,
                    "номинал",
                    ("+ " + " + ".join(terms)).replace("+ -", "- ") if terms else "",
                    "радиус",
                    display(r["radius"]),
                )


def main(argv):
    from . import calibrate_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "calibrate",
        "Общие ошибки коэффициентов отклика",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=calibrate_lean,
    )
