"""Turn a repair support into linear tests of every metric defect coefficient."""

import sympy as sp

from .repair_metric import family
from .resolve_models import check


def transfer(report, coordinates, law=None, budget=1):
    models = report["models"]
    if law is None:
        check(len(models) == 1, "Для нескольких моделей укажите --law (с нуля)")
        law = 0
    check(0 <= law < len(models) and models[law]["ids"], "Нужна модель с поправкой")
    old = report["input"]
    free = [f"c{i}" for i in range(16) if f"c{i}" not in old["variables"]]
    names = free[: len(models[law]["ids"])]
    xs, y, _, defect = family(report, coordinates, models[law], tuple(map(sp.Symbol, names)))
    effects = {
        "d" + "_".join(map(str, powers)): str(expr) for powers, expr in sp.Poly(defect, *xs).terms()
    }
    inputs = {
        "parameters": names,
        "variables": old["variables"],
        "channels": {"orbit": str(y)},
        "data": [],
        "probes": [],
        "effects": effects,
        "joint": list(effects),
        "budget": budget,
    }
    for g in old["series"]:
        for row in g["rows"]:
            if g["part"] == "train":
                inputs["data"].append(
                    [f"r{len(inputs['data'])}", "orbit", row[1:-2], row[-2], row[-1]]
                )
            else:
                inputs["probes"].append(
                    [f"q{len(inputs['probes'])}", "orbit", row[1:-2], row[-1], 1]
                )
    return inputs
