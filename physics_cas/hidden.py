"""Infer interactions missing from a full family of linear constitutive data."""

import json

import sympy as sp

from . import hidden_bound, hidden_cone, lab
from .causality_symbol import check, strings
from .hidden_probes import infer
from .hidden_space import discover, unitary

FORMAT = "physics-cas/hidden/1"


def run(spec):
    check(isinstance(spec, dict) and "fields" in spec)
    keys = set(spec) - {"fields", "fixed", "readings", "rays", "interval"}
    extra = {}
    if keys == {"seed", "multiply"}:
        check("fixed" not in spec and type(spec["fields"]) is int and 1 <= spec["fields"] <= 3)
        seed = spec["seed"]
        factors = spec["multiply"]
        check(isinstance(seed, str) and seed != "0")
        if factors == "unitary":
            factor, extra["unitary"] = unitary(spec["fields"])
            factors = [factor]
        check(isinstance(factors, list) and factors and all(isinstance(c, str) for c in factors))
        terms = [seed] + ["(" + seed + ")*(" + v + ")" for v in factors]
        space = discover({"fields": spec["fields"], "terms": terms})
        check(
            space.report["hidden"] == len(terms),
            "Нужны независимые невидимые поправки к исходному закону",
        )
        inputs = spec | {"fixed": {"0": "1"}}
    else:
        check(keys in ({"degree"}, {"terms"}))
        space = discover(spec)
        inputs = spec
    check("interval" not in spec or "rays" in spec)
    data, rows, particular, basis = infer(space, inputs)
    report = {"format": FORMAT, "input": spec, "space": space.report, "fit": data, **extra}
    if particular is None:
        return report, space, rows, None
    sample = particular if not basis else None
    if "rays" in spec:
        check(
            len(basis) <= 1 and ("interval" in spec) == bool(basis),
            "Для проверки лучей нужен один закон или один свободный коэффициент с интервалом",
        )
        if basis:
            weights = tuple(
                a + hidden_cone.parameter * b for a, b in zip(particular, basis[0], strict=True)
            )
        else:
            weights = particular
        scan = hidden_cone.scan(space, weights, spec["rays"], spec.get("interval"))
        report["weak"] = scan
        if "sample" in scan:
            at = {hidden_cone.parameter: sp.Rational(scan["sample"])}
            sample = tuple(w.xreplace(at) for w in weights)
    if sample is not None:
        report["example"] = {
            "weights": strings(sample),
            "deformation": str(sp.factor(space.density(sample))),
        }
        bound = hidden_bound.certificate(space, sample)
        if bound:
            report["uniform"] = bound
    return report, space, rows, sample


def study(spec):
    return run(spec)[0]


def observe(parent, data):
    if isinstance(data, dict) and "multiply" in data:
        return dress(parent, data)
    check(
        isinstance(data, dict) and data and set(data) <= {"readings", "values", "rays", "interval"}
    )
    check(not {"readings", "values"} <= set(data))
    spec = parent["input"].copy()
    if "values" in data:
        plan = parent["fit"]["plan"]
        values = data["values"]
        check(isinstance(values, list) and 1 <= len(values) <= len(plan))
        metadata = {"degree": spec["degree"]} if "degree" in spec else {}
        data = {k: v for k, v in data.items() if k != "values"} | {
            "readings": [
                {"point": p["point"], "order": p["order"], "value": v, **metadata}
                for p, v in zip(plan, values, strict=False)
            ]
        }
    if "readings" in data:
        readings = data["readings"]
        check(isinstance(readings, list) and readings)
        spec["readings"] = spec.get("readings", []) + readings
        if "interval" in spec:
            trial = study({k: v for k, v in spec.items() if k not in ("interval", "rays")})
            if trial["fit"]["status"] != "family":
                spec.pop("interval")
    if "rays" in data:
        old = spec.get("rays", {})
        fresh = data["rays"]
        check(isinstance(fresh, dict) and fresh and not old.keys() & fresh.keys())
        spec["rays"] = old | fresh
    if "interval" in data:
        spec["interval"] = data["interval"]
    return study(spec)


def dress(parent, data):
    """New hypothesis: keep the leading law and multiply by invariant corrections."""
    check(isinstance(data, dict) and {"multiply"} <= set(data) <= {"multiply", "rays", "interval"})
    check(parent["fit"]["status"] == "identified")
    seed = parent["example"]["deformation"]
    spec = data | {"fields": parent["input"]["fields"], "seed": seed}
    if "readings" in parent["input"]:
        spec["readings"] = parent["input"]["readings"]
    return study(spec)


def to_cone(parent, data):
    from . import causality

    check(
        "example" in parent
        and isinstance(data, dict)
        and {"point"} <= set(data) <= {"point", "normals"}
    )
    return causality.study({"hidden": parent["input"], **data})


def audit(report):
    new = study(report["input"])
    check(lab.encode(report) == lab.encode(new), "Не воспроизводится расчёт hidden")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    space = report["space"]
    print(
        "Кандидатов",
        space["terms"],
        "тождеств",
        space["identities"],
        "скрытых взаимодействий",
        space["hidden"],
    )
    fit = report["fit"]
    print("Наблюдения", fit["status"])
    for row in fit.get("plan", [])[:6]:
        print("Проба порядка", row["order"], row["point"])
    if "weak" in report:
        print("Проверка на лучах", report["weak"]["status"])
    if "example" in report:
        print("Пример", report["example"]["deformation"])


def main(argv):
    from . import hidden_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "hidden",
        "Поиск нелинейных взаимодействий, невидимых в линейном отклике",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=hidden_lean,
    )
