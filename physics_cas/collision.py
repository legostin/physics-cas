"""Identify field interactions from amplitude coefficients of pulse arrival times."""

import json
from dataclasses import replace

import sympy as sp

from . import hidden, lab
from .causality_symbol import strings
from .collision_series import check, factor, fields, propagate, read, unpack
from .hidden_probes import components, design
from .uplift_system import Equation, contradiction, dot, linear, number

FORMAT = "physics-cas/collision/1"


def vacuum(space):
    """Restrict the complete column polynomials, retaining dependencies between modes."""
    axial = [i for i, key in enumerate(space.order) if key[1:] in ("1", "23")]
    cols = []
    for levels in space.coefficients:
        table = {}
        for order, p in levels.items():
            part = {k: c for k, c in p.items() if not any(k[i] for i in axial)}
            if part:
                table[order] = p.ring.from_dict(part)
        cols.append(table)
    return replace(space, coefficients=tuple(cols))


def schedule(space, offset, basis, strategy, step):
    empty, blind = design(vacuum(space), offset, basis, step)
    if strategy == "low_power":
        plan, rest = design(space, offset, basis, step)
        check(not rest)
    elif strategy == "vacuum":
        plan = empty
    else:
        extra, rest = design(space, offset, blind, step)
        check(not rest)
        plan = empty + extra
    result = []
    for p in plan:
        point = components(space, p["point"])
        power = p["order"] - 2
        pulse = unpack(point) | {"power": power}
        _, d, h, a, b = read(pulse, space.m)
        check(fields(d, h, a, b) == point)
        result.append({"pulse": pulse, "factor": str(factor(power, a)), "weights": p["weights"]})
    return result, blind


def quartic(space, offset, point):
    """Nonlinear part of the normalized fourth-order delay, -P₂,A · P₂,B / 4."""
    n = 3 * space.m
    grad = [sp.S.Zero] * (2 * n)
    for w, levels in zip(offset, space.coefficients, strict=True):
        if w and 4 in levels:
            for j in range(n):
                if j % 3:
                    for i in (j, n + j - 1):
                        grad[i] += w * sp.Rational(levels[4].diff(i)(*point))
    return sum((grad[n + j - 1] ** 2 - grad[j] ** 2) for j in range(n) if j % 3) / 4


def calibrate(space, offset, basis, plan, pulse):
    power, d, h, a, b = read(pulse, space.m)
    point = fields(d, h, a, b)
    row = space.row(point, power + 2)
    c = factor(power, a)
    bias = sp.S.Zero
    # At zero bias field, the axial electric equation has the exact root zero.
    # The first possible iteration of a degree-eight vertex is of order 12 in delay.
    if power > 2 and (any(d) or any(h)):
        for item in plan:
            if item["order"] <= power:
                coeff = tuple(map(sp.Rational, item["weights"]))
                check(
                    all(not dot(coeff, v) for v in basis),
                    "Сначала определите все меньшие поперечные порядки на фонах",
                )
        if power == 4:
            bias = quartic(space, offset, point)
        elif any(offset):
            out = propagate(space, offset, pulse)
            bias = sp.Rational(out["right"]["delay"][str(power)]) / c - dot(row, offset)
    return c, bias, row, point


def fit(space, prior, rows, readings):
    start = prior["fit"]
    check(start["status"] != "conflict", "Исходные ограничения hidden несовместимы")
    offset = tuple(map(sp.Rational, start["offset"]))
    basis = [tuple(map(sp.Rational, v)) for v in start["kernel"]]
    log = []
    for i, item in enumerate(readings):
        check(isinstance(item, dict) and set(item) == {"pulse", "delay"})
        pulse = item["pulse"]
        c, bias, row, x = calibrate(space, offset, basis, start["plan"], pulse)
        normalized = number(item["delay"]) / c
        adjusted = normalized - bias
        log.append(
            {
                "factor": str(c),
                "normalized": str(normalized),
                "cascade": str(bias),
                "weights": strings(row),
                "reading": {
                    "order": pulse["power"] + 2,
                    "value": str(adjusted),
                    "point": {k: str(t) for k, t in zip(space.order, x, strict=True) if t},
                },
            }
        )
        rows.append(Equation("delay." + str(i), row, adjusted))
        offset, basis = linear(rows)
        if offset is None:
            check(i + 1 == len(readings), "Есть данные после несовместимого наблюдения")
            break
    return offset, basis, log


def run(spec):
    check(
        isinstance(spec, dict)
        and {"hidden"} <= set(spec) <= {"hidden", "strategy", "step", "readings", "forecast"}
    )
    strategy = spec.get("strategy", "few_backgrounds")
    check(strategy in ("few_backgrounds", "vacuum", "low_power"))
    step = number(spec.get("step", "1"))
    check(step > 0)
    readings, forecast = spec.get("readings", []), spec.get("forecast", [])
    check(isinstance(readings, list) and len(readings) <= 256)
    check(isinstance(forecast, list) and len(forecast) <= 16)
    prior, space, rows, _ = hidden.run(spec["hidden"])
    offset, basis, log = fit(space, prior, rows, readings)
    report = {"format": FORMAT, "input": spec, "basis": strings(space.modes), "calibration": log}
    if offset is None:
        check(not forecast)
        w = {rows[int(i)].kind: c for i, c in contradiction(rows).items()}
        return report | {"status": "conflict", "contradiction": w}, rows
    plan, blind = schedule(space, offset, basis, strategy, step)
    status = "identified" if not basis else "open" if plan else "blind"
    report.update(
        status=status,
        plan=plan,
        offset=strings(offset),
        kernel=[strings(v) for v in basis],
        vacuum_rank=len(basis) - len(blind),
        vacuum_kernel=[strings(v) for v in blind],
    )
    if not basis:
        report["deformation"] = str(sp.factor(space.density(offset)))
    if forecast:
        check(not basis, "Для прогноза нужен определённый закон")
        report["forecast"] = [propagate(space, offset, pulse) for pulse in forecast]
    return report, rows


def study(spec):
    return run(spec)[0]


def observe(parent, data):
    check(parent["status"] != "conflict" and isinstance(data, dict) and data)
    check(set(data) <= {"values", "readings", "strategy", "step", "forecast"})
    spec = parent["input"].copy()
    if "values" in data:
        values = data["values"]
        check(
            "readings" not in data
            and isinstance(values, list)
            and 1 <= len(values) <= len(parent["plan"])
        )
        data = data.copy()
        data.pop("values")
        data["readings"] = [
            {"pulse": p["pulse"], "delay": d} for p, d in zip(parent["plan"], values, strict=False)
        ]
    if "readings" in data:
        check(isinstance(data["readings"], list) and data["readings"])
        data = data | {"readings": spec.get("readings", []) + data["readings"]}
        spec.pop("forecast", None)
    return study(spec | data)


def simulate(parent, model):
    """Solve the field equations for a second law and retain only requested timings."""
    _, space, _, weights = hidden.run(model["input"])
    check(weights is not None and parent["plan"] and space.m == parent["input"]["hidden"]["fields"])
    values = []
    for p in parent["plan"]:
        wave = p["pulse"]
        values.append(propagate(space, weights, wave)["right"]["delay"][str(wave["power"])])
    return observe(parent, {"values": values})


def recover(parent):
    check(parent["status"] == "identified")
    base = hidden.study(parent["input"]["hidden"])
    data = [x["reading"] for x in parent["calibration"]]
    result = hidden.observe(base, {"readings": data}) if data else base
    check(result["fit"]["status"] == "identified" and result["fit"]["offset"] == parent["offset"])
    return result


def audit(report):
    new = study(report["input"])
    check(lab.encode(report) == lab.encode(new), "Не воспроизводится расчёт collision")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Результат", report["status"])
    if "contradiction" in report:
        print("Противоречие", report["contradiction"])
        return
    print(
        "Свободных параметров",
        len(report["kernel"]),
        "из них различимы без фона",
        report["vacuum_rank"],
    )
    if report["plan"]:
        print("Первая проба", report["plan"][0]["pulse"])
    if "deformation" in report:
        print("Взаимодействие", report["deformation"])
    for row in report.get("forecast", []):
        print("Задержки", row)


def main(argv):
    from . import collision_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "collision",
        "Поиск взаимодействий по задержкам встречных волн",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=collision_lean,
    )
