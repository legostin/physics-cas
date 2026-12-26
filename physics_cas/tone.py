"""Phase-independent tests for a common sinusoid in irregular clock comparisons."""

import json
from fractions import Fraction as Q

from . import lab
from .calibrate import display
from .levels_models import number
from .tone_circle import Cut, check
from .tone_data import Series, parse_rows, reduce_series, solve
from .tone_projection import project

FORMAT = "physics-cas/tone/1"


def study(spec):
    check(
        isinstance(spec, dict)
        and "period" in spec
        and spec.keys()
        <= {
            "period",
            "response",
            "precision",
            "readings",
            "cuts",
            "jitter",
            "drift",
            "amplitude",
            "model",
            "field",
        }
    )
    period = number(spec["period"])
    response = number(spec.get("response", 1))
    precision = spec.get("precision", 14)
    check(type(precision) is int and 1 <= precision <= 36 and period > 0 and response > 0)
    check(("readings" in spec) != ("cuts" in spec))
    report = {"format": FORMAT, "input": spec}
    if "readings" in spec:
        drift = spec.get("drift", False)
        check(type(drift) is bool)
        samples = parse_rows(spec["readings"], period, number(spec.get("jitter", 0)))
        series = Series(samples, drift)
        cuts, solution, witness = reduce_series(series, precision)
        report.update(evidence=witness, cuts=[c.values() for c in cuts], mode="series")
    else:
        check(not {"jitter", "drift"} & spec.keys())
        rows = spec["cuts"]
        check(isinstance(rows, list) and len(rows) <= 512)
        cuts = sorted({Cut.read(row) for row in rows})
        solution = solve(cuts, precision)
        report.update(mode="contrasts")

    def convert(v):
        return None if v is None else Q(v) / response

    inner = convert(solution["inner"]["witness"]["amplitude"])
    outer = convert(solution["outer"]["upper"])
    check(outer is None or (inner is not None and inner <= outer))
    report.update(
        solution,
        inside=None if inner is None else str(inner),
        upper=None if outer is None else str(outer),
        status="forecast",
    )
    check(("model" in spec) == ("field" in spec))
    if "model" in spec:
        report["projection"] = project(spec["model"], spec["field"], period, inner, outer)
    if "amplitude" in spec:
        a = number(spec["amplitude"])
        check(a >= 0 and "field" not in spec)
        report["status"] = (
            "refuted"
            if outer is not None and a > outer
            else ("inside" if inner is None or a <= inner else "unresolved")
        )
    return report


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
        isinstance(data, dict) and data.keys() == {"amplitude"} and parent["status"] == "forecast"
    )
    return study(parent["input"] | data)


def audit(report):
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Отчёт tone не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Период", report["input"]["period"], "тип данных", report["mode"])
    for key, title in (("inside", "Достижимая амплитуда"), ("upper", "Верхняя граница")):
        print(title, display(report[key]) if report[key] is not None else "нет конечной границы")
    if "projection" in report:
        p = report["projection"]
        print("Профилей", p["profiles"])
        for k, d in p["fractions"].items():
            print("Доля", k, "при базовых параметрах", d["nominal"], "на диапазоне", d["box"])
    print("Статус", report["status"])


def main(argv):
    from . import spectral_cli, tone_lean

    return spectral_cli.main(
        argv,
        "tone",
        "Ограничения на гармонику при неизвестной фазе",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=tone_lean,
    )
