"""A mass-independent necessary energy test, with a sharp mixed-mode correction."""

import json
from fractions import Fraction as Q
from math import isqrt

from . import lab
from .budget_fit import Witness, check, collect, observations, rank, robust
from .calibrate import display
from .levels_models import number

FORMAT = "physics-cas/budget/1"


def minimum_ratio(x):
    """Lower enclosure of the least r >= 1 satisfying (r+1/r)/2 >= x."""
    if x <= 1:
        return Q(1)
    z = x * x - 1
    u = 10**24
    return x + Q(isqrt(z.numerator * u**2 // z.denominator), u)


def restrict(lower, law):
    check(isinstance(law, dict) and law.keys() == {"norm", "gain", "fraction", "ratio"})
    L, g, f, r = (number(law[k]) for k in ("norm", "gain", "fraction", "ratio"))
    check(L >= 0 and g > 0 and 0 <= f <= 1 and r >= 1)
    factor = (r + 1 / r) / 2
    upper = L * g * f * factor
    return {
        "upper": str(upper),
        "factor": str(factor),
        "fraction_lower": str(lower / (L * g * factor)) if L else (None if lower else "0"),
        "ratio_lower": str(minimum_ratio(lower / (L * g * f)))
        if L * f
        else (None if lower else "1"),
        "status": "refuted" if lower > upper else "unresolved",
    }


def project(lower, model, field):
    from .mirror_models import parse
    from .tone_projection import response

    check(isinstance(model, dict) and "opened" not in model)
    check(isinstance(field, dict) and field.keys() == {"gain", "fractions"})
    g = number(field["gain"])
    fs = field["fractions"]
    check(g > 0 and isinstance(fs, list) and 1 <= len(fs) <= 16)
    fs = list(map(number, fs))
    check(len(fs) == len(set(fs)) and 0 <= min(fs) and max(fs) <= 1)
    p = parse(model)
    coeff = [response(p, x) for x in p.axes]
    check(coeff)
    return {
        "profiles": len(coeff),
        "variation": model["variation"],
        "max_response": str(max(hi for _, _, hi in coeff)),
        "fractions": {
            str(f): {
                "nominal": sum(g * f * x < lower for x, _, _ in coeff),
                "box": sum(g * f * x < lower for _, _, x in coeff),
            }
            for f in fs
        },
    }


def study(spec):
    check(isinstance(spec, dict) and ("readings" in spec) != ("contrasts" in spec))
    check(
        spec.keys()
        <= {
            "readings",
            "jitter",
            "multiplier",
            "response",
            "contrasts",
            "losses",
            "law",
            "model",
            "field",
        }
    )
    check(("model" in spec) == ("field" in spec) and not ("model" in spec and "law" in spec))
    n = spec.get("losses", 0)
    response = number(spec.get("response", 1))
    check(type(n) is int and 0 <= n <= 2 and response > 0)
    if "readings" in spec:
        rows = observations(
            spec["readings"], number(spec.get("multiplier", 1)), number(spec.get("jitter", 0))
        )
        records = rank(collect(rows))
        mode = "series"
    else:
        check(not {"jitter", "multiplier"} & spec.keys())
        cuts = spec["contrasts"]
        check(isinstance(cuts, list) and len(cuts) <= 512)
        records = rank(Witness.parse(w) for w in cuts)
        mode = "contrasts"
    levels = []
    for q in range(n + 1):
        value, bad, used = robust(records, q)
        levels.append(
            {
                "losses": q,
                "lower": str(value),
                "normalized": str(value / response),
                "removed": bad,
                "cover": used,
            }
        )
    result = {
        "input": spec,
        "format": FORMAT,
        "mode": mode,
        "positive": len(records),
        "levels": levels,
        "status": "forecast",
    }
    low = Q(levels[-1]["normalized"])
    if "law" in spec:
        test = restrict(low, spec["law"])
        result.update(test=test, status=test["status"])
    if "model" in spec:
        result["projection"] = project(low, spec["model"], spec["field"])
    return result


def join(first, second, field):
    from . import mirror

    check(
        first["format"] == mirror.FORMAT
        and second["format"] == FORMAT
        and first["status"] in ("forecast", "no_clock")
        and second["status"] == "forecast"
        and "model" not in second["input"]
    )
    return study(second["input"] | {"model": first["input"], "field": field})


def observe(parent, data):
    check(
        isinstance(data, dict)
        and data.keys() == {"law"}
        and parent["status"] == "forecast"
        and "model" not in parent["input"]
    )
    return study(parent["input"] | data)


def audit(report):
    result = study(report["input"])
    check(lab.encode(report) == lab.encode(result), "Результат budget не воспроизводится")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Троек с положительной границей", report["positive"])
    for k in report["levels"]:
        print("Потери", k["losses"], "нижняя граница кривизны", display(k["normalized"]))
    if "test" in report:
        r = report["test"]
        print(
            "Предел модели",
            display(r["upper"]),
            "нижняя граница доли",
            display(r["fraction_lower"])
            if r["fraction_lower"] is not None
            else "нет конечной доли",
            "нижняя граница отношения частот",
            display(r["ratio_lower"])
            if r["ratio_lower"] is not None
            else "нет конечного отношения",
        )
    if "projection" in report:
        p = report["projection"]
        print("Профилей", p["profiles"])
        for k, t in p["fractions"].items():
            print(
                "Доля",
                k,
                "не хватает энергии при базовых параметрах",
                t["nominal"],
                "на диапазоне",
                t["box"],
            )
    print("Статус", report["status"])


def main(argv):
    from . import budget_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "budget",
        "Необходимая энергия квадратичного отклика",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=budget_lean,
    )
