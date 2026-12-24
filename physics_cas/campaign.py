"""Choose a joint measurement, generate separating observables and condition on readings."""

import json

from . import lab
from .campaign_models import check, compile_models, parse
from .campaign_plan import choose, priorities, simplify

FORMAT = "physics-cas/campaign/1"


def study(spec, *, proof=None):
    p = parse(spec)
    models, trials = compile_models(p, proof)
    plans, best = choose(p, models, proof)
    if any(not c.points for c in p.sections.values()):
        status = "inconsistent"
    elif not models:
        status = "rejected"
    elif len(models) == 1:
        status = "identified"
    elif not best:
        status = "exhausted"
    else:
        status = "separable" if best["worst"] == 1 else "ambiguous"
    simple = (
        simplify(p, models, plans[best["index"]], spec["denominator"], proof)
        if best and "denominator" in spec
        else []
    )
    return {
        "checks": {k: v.report() for k, v in p.sections.items()},
        "priorities": priorities(models, plans),
        "simplified": simple,
        "format": FORMAT,
        "input": spec,
        "spent": p.spent,
        "remaining": p.budget - p.spent,
        "models": trials,
        "active": list(models),
        "status": status,
        "plans": plans,
        "plan": best,
    }


def observe(parent, data):
    check(
        isinstance(data, dict)
        and set(data) == {"readings"}
        and isinstance(data["readings"], dict)
        and data["readings"]
    )
    spec = parent["input"]
    old = spec.get("observed", {})
    check(not old.keys() & data["readings"].keys(), "Показание уже было открыто")
    result = study(spec | {"observed": old | data["readings"]})
    check(set(result["active"]) <= set(parent["active"]))
    return result


def audit(report, *, proof=None):
    result = study(report["input"], proof=proof)
    check(lab.encode(report) == lab.encode(result), "Отчёт campaign не воспроизводится")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Статус", r["status"])
    print("Совместимые наборы", [r["models"][i]["effects"] for i in r["active"]])
    if r["status"] == "inconsistent":
        print(
            "Несовместимые контрольные измерения",
            [k for k, v in r["checks"].items() if not v["vertices"]],
        )
    if r["priorities"]:
        target = r["priorities"][0]
        print(
            "Самая дешёвая отдельная проверка",
            r["models"][target["model"]]["effects"],
            target["probes"],
        )
    if plan := r["plan"]:
        print("Выбраны", plan["selected"])
        print("В худшем случае останется", plan["worst"])
        print("Критический масштаб ошибок", plan["critical"])
    for rule in r["simplified"]:
        if rule["separates"]:
            print("Проверенные веса", rule["models"], rule["weights"])


def main(argv):
    from . import campaign_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "campaign",
        "Совместная проверка гипотез и выбор измерений",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=campaign_lean,
    )
