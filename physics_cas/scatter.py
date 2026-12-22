"""Synthesize passive layers from power-only data, then design a falsification test."""

import json
from dataclasses import dataclass
from fractions import Fraction as Q

from . import lab
from .bridge_models import num
from .drive_models import check, integer
from .enclose_family import Band
from .interval_design import choose, fit
from .scatter_fields import duals, export, reductions
from .scatter_flux import CHANNELS, balance, envelope, transfer
from .scatter_inverse import impedance, recover, strings
from .scatter_stress import stress
from .waves_models import labels


@dataclass
class Experiment:
    order: int
    left: Q
    right: Q | None
    training: dict
    sweep: tuple | None
    points: dict
    budget: int
    data: dict
    opened: dict
    stress: Q | None


__all__ = ["audit", "export", "main", "observe", "read", "replay", "study", "summary"]


def read(spec):
    required = {"order", "left", "samples"}
    check(
        isinstance(spec, dict)
        and required
        <= set(spec)
        <= required | {"right", "points", "data", "opened", "budget", "sweep", "stress"}
    )
    left = num(spec["left"])
    right = num(spec["right"]) if "right" in spec else None
    check(left > 0 and (right is None or right > 0))
    training = {}
    check(isinstance(spec["samples"], list) and 1 <= len(spec["samples"]) <= 32)
    for row in spec["samples"]:
        check(isinstance(row, list) and len(row) == 3)
        x, incident, reflected = map(num, row)
        check(
            -1 <= x <= 1 and x not in training and 0 <= reflected < incident,
            "Нужны разные косинусы и допустимые потоки при калибровке без потерь",
        )
        training[x] = reflected / incident
    sweep = None
    if "sweep" in spec:
        aux = spec["sweep"]
        check(isinstance(aux, dict) and set(aux) == {"radius", "samples"})
        radius = num(aux["radius"])
        check(
            0 < radius < 1 and isinstance(aux["samples"], list) and 1 <= len(aux["samples"]) <= 32
        )
        rows = {}
        for row in aux["samples"]:
            check(isinstance(row, list) and len(row) == 4)
            x, incident, reflected, through = map(num, row)
            check(
                -1 <= x <= 1
                and x not in rows
                and incident > 0
                and reflected >= 0
                and through > 0
                and reflected + through <= incident
            )
            rows[x] = (reflected / through, incident / through)
        sweep = (radius, rows)
    points = {}
    for key in labels(spec.get("points", {})):
        row = spec["points"][key]
        check(isinstance(row, list) and len(row) == 6 and row[0] in CHANNELS)
        x, lo, hi, e = map(num, row[1:5])
        check(-1 <= x <= 1 and 0 < lo <= hi <= 1 and e >= 0)
        points[key] = (row[0], x, Band(lo, hi), e, integer(row[-1], 1, 10000))
    check(len(points) <= 32)

    def values(field):
        rows = spec.get(field, {})
        check(set(labels(rows)) <= set(points))
        return {k: num(rows[k]) for k in sorted(rows)}

    data, opened = values("data"), values("opened")
    check(not set(data) & set(opened))
    tolerance = num(spec["stress"]) if "stress" in spec else None
    check(tolerance is None or sweep is not None and tolerance >= 0)
    return Experiment(
        integer(spec["order"], 0, 16 if sweep else 5),
        left,
        right,
        training,
        sweep,
        points,
        integer(spec.get("budget", 0), 0, 10000),
        data,
        opened,
        tolerance,
    )


def study(spec):
    p = read(spec)
    info, models = recover(p)
    result = {"format": "physics-cas/scatter/1", "input": spec, "inverse": info, "models": {}}
    if not models:
        check(not p.opened and "opened" not in spec, "Нет рассчитанного плана")
        return result
    forecasts = {}
    for name, r in models.items():
        n, d, back, k = transfer(r)
        result["models"][name] = {
            "impedances": strings(impedance(p.left, r)),
            "interfaces": strings(r),
            "left": strings(n),
            "right": strings(back),
            "denominator": strings(d),
            "throughput": str(k),
        }
        forecasts[name] = {label: envelope(r, pt) for label, pt in p.points.items()}
        check(all(forecasts[name][key] for key in p.data), "Недостаточная точность на данных")
    plan = choose(p, forecasts, p.data)
    result.update(forecasts=forecasts, plan=plan, duals=duals(models), reductions=reductions())
    result["balance"] = {
        name: {
            key: balance(models[name], p.points[key][1], p.points[key][2].mid)
            for key in plan["selected"]
        }
        for name in plan["active"]
    }
    if p.stress is not None:
        result["stress"] = {name: stress(p, r) for name, r in models.items()}
    if "opened" in spec:
        check(p.opened and sorted(p.opened) == plan["selected"], "Нужны в точности выбранные пробы")
        result["validation"] = {k: fit(forecasts[k], p.data | p.opened) for k in plan["active"]}
        result["survivors"] = [k for k, s in result["validation"].items() if s != "excluded"]
    return result


def audit(r):
    fresh = study(r["input"])
    check(lab.encode(fresh) == lab.encode(r), "Не воспроизводится отчёт scatter")
    return fresh


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, values):
    check(isinstance(values, dict) and set(values) == {"opened"} and "opened" not in r["input"])
    fresh = study(r["input"] | values)
    check(all(fresh[k] == v for k, v in r.items() if k != "input"), "Изменился план")
    return fresh


def summary(r):
    print("Обратная задача •", r["inverse"]["status"], "• профилей", len(r["models"]))
    for name, m in r["models"].items():
        print(name, "•", *m["impedances"])
    if "plan" in r:
        print(
            "План •",
            *(r["plan"]["selected"] or ["пусто"]),
            "• разделено пар",
            r["plan"]["separated"],
        )
    for name, row in r.get("stress", {}).items():
        print(
            name,
            "• обращение порядка границ •",
            row["status"],
            "• проверка",
            *row["experiment"]["selected"],
        )
    if "validation" in r:
        print("Остались •", *r["survivors"])


def main(argv):
    from . import scatter_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "scatter",
        "Обратное рассеяние по мощности",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=scatter_lean,
    )
