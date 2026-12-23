"""Search for one constitutive law across entire charged families."""

import json

import sympy as sp

from . import lab
from .atlas_fit import (
    compare,
    excluded_loci,
    family,
    fit,
    guards,
    infer,
    lapse,
    r,
    source,
    variables,
)
from .atlas_optics import derivatives, probe
from .atlas_scan import scan
from .causality_symbol import check, strings
from .expressions import Expressions, symbols
from .uplift_system import number, vector

FORMAT = "physics-cas/atlas/1"


def recover(spec):
    check(isinstance(spec, dict) and "fields" in spec)
    xs = variables(spec["fields"])
    inputs = set(spec) - {"fields", "points", "paths", "tests"}
    if inputs == {"lapse"}:
        check(spec["lapse"])
        h, data = family(xs, spec["lapse"])
    elif inputs in ({"energy"}, {"energy", "add_sqrt"}):
        lang = Expressions(xs)
        check(spec["energy"])
        h = sp.cancel(sum(lang.vector(spec["energy"])))
        if "add_sqrt" in spec:
            check(
                spec["add_sqrt"] and not {"paths", "tests"} & set(spec),
                "Корень поддерживается для отдельных состояний",
            )
            rad = sp.cancel(sum(lang.vector(spec["add_sqrt"])))
            check(rad != 0)
            h += sp.sqrt(rad)
        data = {"status": "common", "nonzero": guards(lang)}
        if "add_sqrt" in spec:
            data["positive"] = str(rad)
    else:
        check(inputs == {"basis", "degree", "train"})
        h, data = infer(xs, spec)
    if h is not None:
        check("add_sqrt" in spec or h.is_rational_function(*xs))
        data["energy"] = str(sp.factor(h))
        sign = sp.factor(h.xreplace({x: -x for x in xs}) - h)
        if sign != 0:
            data["status"] = "reversal_failed"
            data["reversal_defect"] = str(sign)
            h = None
    data["order"] = strings(xs)
    return xs, h, data


def validate_root(xs, spec):
    rad = sum(Expressions(xs).vector(spec["add_sqrt"]))
    check(isinstance(spec.get("points"), dict))
    for row in spec["points"].values():
        check(isinstance(row, dict) and "state" in row)
        at = dict(zip(xs, vector(row["state"], len(xs)), strict=True))
        val = rad.xreplace(at)
        check(
            val.is_positive and sp.sqrt(val).is_Rational,
            "Нужен положительный рациональный корень в точке",
        )


def study(spec):
    xs, h, data = recover(spec)
    report = {"format": FORMAT, "input": spec, "law": data}
    if h is None:
        check(
            not {"points", "paths", "tests"} & set(spec),
            "Для прогнозов сначала определите общий закон в заданном классе",
        )
        return report
    domain = excluded_loci(xs, spec)
    if "tests" in spec:
        check(
            isinstance(spec["tests"], dict)
            and not spec["tests"].keys() & spec.get("train", {}).keys()
        )
        report["tests"] = compare(h, xs, spec["tests"], domain)
    if "points" in spec or "paths" in spec:
        jets = derivatives(xs, h)
        if "add_sqrt" in spec:
            validate_root(xs, spec)
        for group, fn in (("points", probe), ("paths", scan)):
            if group not in spec:
                continue
            raw = spec[group]
            check(isinstance(raw, dict) and raw)
            symbols(list(raw))
            report[group] = {k: fn(xs, h, jets, raw[k], domain) for k in sorted(raw)}
    return report


def observe(parent, data):
    check(isinstance(data, dict) and data and set(data) <= {"train", "tests", "points", "paths"})
    new = parent["input"].copy()
    if "train" in data:
        check("train" in new and parent["law"]["status"] == "family", "Обучение уже завершено")
    for key, rows in data.items():
        before = new.get(key, {})
        check(isinstance(rows, dict) and rows and not before.keys() & rows.keys())
        new[key] = before | rows
    return study(new)


def from_radial(parent, data):
    check(
        "radial" in parent
        and isinstance(data, dict)
        and set(data) == {"fields", "basis", "degree", "name", "charges"}
    )
    first = {"charges": data["charges"], "lapse": parent["input"]["radial"]["lapse"]}
    return study(
        {k: data[k] for k in ("fields", "basis", "degree")} | {"train": {data["name"]: first}}
    )


def predict(parent, data):
    """Return the full geometry at a held-out mass and charge vector."""
    from . import causality

    check(isinstance(data, dict) and set(data) == {"charges", "mass"} and "lapse" in parent["law"])
    m = parent["input"]["fields"]
    q = vector(data["charges"], 2 * m)
    mass = number(data["mass"])
    xs, h, law = recover(parent["input"])
    check(h is not None and law == parent["law"])
    run, _ = fit(xs, parent["input"])
    f = sp.cancel(lapse(run, q, mass))
    check(sp.cancel(source(f) - h.xreplace(dict(zip(xs, (v / r**2 for v in q), strict=True)))) == 0)
    return causality.study({"radial": {"lapse": str(sp.expand(f))}})


def audit(report):
    new = study(report["input"])
    check(lab.encode(report) == lab.encode(new), "Не воспроизводится расчёт atlas")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    law = report["law"]
    print("Общий закон", law["status"], law.get("energy", law.get("defects", "")))
    if "next_charges" in law:
        print(
            "Свободных коэффициентов",
            len(law["kernel"]),
            "Дополнительные заряды",
            law["next_charges"],
        )
    for name, item in report.get("tests", {}).items():
        print("Перенос", name, item["status"], item["residual"])
    for name, item in report.get("points", {}).items():
        print(name, item["status"])
        if "test" in item:
            print(
                "Минимум максимального v²",
                item["minimum_squared"]["largest"],
                "при ограничении v² ≤",
                item["test"]["cap"],
                "найдено примеров",
                item["admitted"],
            )
    for name, item in report.get("paths", {}).items():
        print("Путь", name)
        for i, point in enumerate(item["points"]):
            print(point["at"], point["status"])
            if i < len(item["bands"]):
                print("До следующей границы", item["bands"][i]["status"])


def main(argv):
    from . import atlas_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "atlas",
        "Общее действие и пределы скоростей волн",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=atlas_lean,
    )
