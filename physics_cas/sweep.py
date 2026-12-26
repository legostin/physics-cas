"""Find the smallest error allowance for a periodic model, then freeze it and predict."""

import json

from . import lab
from .calibrate import display
from .dual_scale import check
from .levels_models import number
from .sweep_basis import interval, parse, periods
from .sweep_solver import cover, forecast, inspect, open_forecast

FORMAT = "physics-cas/sweep/1"


def study(spec):
    check(isinstance(spec, dict) and ("band" in spec) == ("target" in spec))
    r = {"format": FORMAT, "input": spec, "status": "forecast"}
    if "band" in spec:
        low, high = interval(spec["band"])
        target = number(spec["target"])
        check(target >= 0)
    if "cells" in spec:
        check(spec.keys() == {"cells", "band", "target"})
        r["mode"] = "contrasts"
        leaves = spec["cells"]
    else:
        check(
            "readings" in spec
            and spec.keys()
            <= {
                "readings",
                "reference",
                "jitter",
                "drift",
                "centroid",
                "periods",
                "grid",
                "band",
                "target",
                "depth",
                "opened",
            }
        )
        p = parse(spec)
        probes, menu = periods(spec)
        check(menu or "band" in spec)
        r.update(forecast(p, probes, menu), mode="series")
        if "opened" in spec:
            check(menu and isinstance(spec["opened"], list))
            r["test"] = open_forecast(parse(spec, spec["opened"]), r)
            r["status"] = r["test"]["status"]
        if "band" in spec:
            depth = spec.get("depth", 6)
            check(type(depth) is int and 0 <= depth <= 16)
            r["cells"] = leaves = cover(p, low, high, target, depth)
        else:
            check("depth" not in spec)
    if "band" in spec:
        r["band"] = inspect(low, high, leaves, target)
        if "picked" not in r:
            r["status"] = r["band"]["status"]
    return r


def observe(parent, data):
    check(
        isinstance(data, dict)
        and data.keys() == {"readings"}
        and parent["status"] == "forecast"
        and "picked" in parent
    )
    return study(parent["input"] | {"opened": data["readings"]})


def audit(report):
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Результат sweep не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    if "null" in r:
        print("Минимальный множитель без колебаний", display(r["null"]["cost"][1]))
    if "picked" in r:
        key = r["picked"]
        best = r["probes"][key]
        print("Выбранный период", display(key), "из", len(r["scores"]))
        print("Границы минимального допуска", display(best["lower"]), display(best["cost"][1]))
    if "test" in r:
        test = r["test"]
        print("Проверка на новых данных", *(display(k) for k in test["cost"]))
        print("Без колебаний", display(test["null"][1]), "сравнение", test["comparison"])
    if "band" in r:
        a = r["band"]
        print("Интервал периодов", r["input"]["band"], "фрагментов", a["cells"])
        print("Нижняя граница", display(a["lower"]), "не закрыто", len(a["gaps"]), a["status"])
    print("Статус", r["status"])


def main(argv):
    from . import spectral_cli, sweep_lean

    return spectral_cli.main(
        argv,
        "sweep",
        "Проверка целого диапазона периодов и прогноза на новых данных",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=sweep_lean,
    )
