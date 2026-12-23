"""Characteristic cone of local gauge theories and a spherical metric filter."""

import json

import sympy as sp

from . import causality_radial, extend, lab
from .causality_cone import cone
from .causality_mix import synthesize
from .causality_symbol import System, check, entries, names
from .causality_ward import aligned, trial
from .expressions import Expressions, symbols
from .uplift_system import number, vector

FORMAT = "physics-cas/causality/1"


def local_jet(spec):
    check(
        {"dimension", "fields", "density"}
        <= set(spec)
        <= {"dimension", "fields", "density", "point", "normals", "aligned", "subtract_sqrt"}
    )
    dim, fields = spec["dimension"], spec["fields"]
    check(type(dim) is int and 2 <= dim <= 4 and isinstance(fields, list) and 1 <= len(fields) <= 4)
    symbols(fields)
    check(all(len(s) == 1 for s in fields), "Для каждого поля нужна одна буква")
    variables = symbols(names(dim, fields))
    parser = Expressions(variables)
    terms = parser.vector(spec["density"])
    check(terms)
    if "subtract_sqrt" in spec:
        rad = sum(parser.vector(spec["subtract_sqrt"]), sp.S.Zero)
        check(rad != 0)
        terms += (-sp.sqrt(rad),)
    point = spec.get("point", {})
    check(isinstance(point, dict) and set(point) <= set(parser.scope))
    at = {x: number(point.get(str(x), "0")) for x in variables}
    check(
        all(g.xreplace(at).is_zero is False and g.xreplace(at).is_finite for g in parser.nonzero),
        "Полюс в точке расчёта",
    )
    if "subtract_sqrt" in spec:
        val = rad.xreplace(at)
        check(
            val.is_positive and sp.sqrt(val).is_Rational,
            "Нужен положительный рациональный корень в точке",
        )
    # Freeze the background only after varying with respect to independent components.
    H = sp.hessian(sum(terms), variables).xreplace(at)
    return System(dim, tuple(fields), H), sum(terms), variables, at


def local(spec):
    sys, density, variables, at = local_jet(spec)
    check(type(spec.get("aligned", False)) is bool)
    if spec.get("aligned"):
        gradient = sp.Matrix([density.diff(v).xreplace(at) for v in variables])
        return sys, {"ward": trial(sys, sp.Matrix([at[v] for v in variables]), gradient)}
    return sys, {}


def build(spec):
    if "hidden" in spec:
        from . import hidden, hidden_cone

        check({"hidden", "point"} <= set(spec) <= {"hidden", "point", "normals"})
        report, space, _, sample = hidden.run(spec["hidden"])
        check(sample is not None, "Нужен определённый пример действия")
        from .hidden_probes import components

        info = {"interaction": report["example"]}
        r = sum(v**2 for v in components(space, spec["point"]))
        if "uniform" in report and r <= sp.Rational(report["uniform"]["norm_squared"]):
            info["uniform"] = report["uniform"]
        return hidden_cone.build(space, sample, spec["point"]), info
    if "extend" not in spec:
        return local(spec)
    check({"mix", "extend"} <= set(spec) <= {"mix", "extend", "normals"})
    parent = extend.study(spec["extend"])
    check("circle" in parent and "transfer" not in parent)
    split, t = synthesize(parent["circle"], spec["mix"])
    sys = split.response(t)
    ones = sp.ones(sys.m, 1)
    p = sp.Matrix([(c - t) / split.d for c in split.profiles])
    h = sp.Matrix([(split.U - c + t) / sys.m for c in split.profiles])
    ward = trial(sys, aligned(sys, p, ones), aligned(sys, ones * split.d / sys.m, -h))
    check(ward["slope"] == "0" and ward["flux"] == str(split.U) and sp.Rational(ward["cost"]) > 0)
    return sys, {"mix": split.record(t), "ward": ward}


def study(spec):
    check(isinstance(spec, dict))
    report = {"format": FORMAT, "input": spec}
    if "radial" in spec:
        check(set(spec) == {"radial"})
        return report | {"radial": causality_radial.analyze(spec["radial"])}
    sys, details = build(spec)
    raw = spec.get("normals", {})
    check(isinstance(raw, dict) and "witness" not in raw)
    symbols(list(raw))
    normals = {k: vector(raw[k], sys.dim) for k in sorted(raw)}
    check(all(sum(x * x for x in n) == 1 for n in normals.values()), "Нужны единичные направления")
    result = cone(sys, normals.values())
    if "uniform" in details:
        check(sys.positive and result["status"] in ("inside", "unresolved"))
        result = {"status": "inside", "source": "volume", "local_test": result}
    if "ward" in details and sp.Rational(details["ward"]["angular"]["value"]) < 0:
        # The variational lower bound needs only K positive.
        result = {"status": "outside", "witness": details["ward"]["angular"], "source": "ward"}
    if "witness" in result:
        n = tuple(map(sp.Rational, result["witness"]["normal"]))
        if n not in normals.values():
            normals["witness"] = n
    modes = (
        {k: sys.spectrum(n, fast="hidden" in spec) for k, n in normals.items()}
        if sys.kinetic
        else {}
    )
    return (
        report
        | details
        | {
            "system": {"order": names(sys.dim, sys.fields), "hessian": entries(sys.hessian)},
            "energy": sys.energy,
            "cone": result,
            "modes": modes,
        }
    )


def from_extend(parent, data):
    check(
        "circle" in parent
        and "transfer" not in parent
        and isinstance(data, dict)
        and {"mix"} <= set(data) <= {"mix", "normals"}
    )
    return study({"extend": parent["input"], **data})


def observe(parent, data):
    check("system" in parent and isinstance(data, dict) and set(data) == {"normals"})
    old = parent["input"]
    extra = data["normals"]
    prior = old.get("normals", {})
    check(isinstance(extra, dict) and extra and not prior.keys() & extra.keys())
    return study(old | {"normals": prior | extra})


def audit(report):
    new = study(report["input"])
    check(lab.encode(new) == lab.encode(report), "Не воспроизводится отчёт causality")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if "radial" in report:
        d = report["radial"]
        print("S =", d["flux"], "   r S'/2 =", d["slope"])
        print("Границы при r > 0", d["positive_roots"])
        for cell in d["open_cells"]:
            print(cell["cell"], cell["status"], "при r =", cell["sample"])
            if "source" in cell:
                print("Источник при K,J > 0", cell["source"])
                if cell["source"] == "magnetic":
                    print("L(X) =", d["magnetic_density"])
            if "angular_squared_at_least" in cell:
                print("В этом интервале v² ≥", d["bound_for_positive_flux_and_nonpositive_slope"])
        return
    print("Энергия", report["energy"])
    print("Конус", report["cone"]["status"])
    if "witness" in report["cone"]:
        print("Отрицательная форма", report["cone"]["witness"])
    for name, item in report["modes"].items():
        print(name, "поляризаций", item["polarizations"], "невещественных корней", item["nonreal"])
        print(
            "Скорости",
            [
                (round(float((sp.Rational(a) + sp.Rational(b)) / 2), 7), m)
                for a, b, m in item["real"]
            ],
        )


def main(argv):
    from . import causality_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "causality",
        "Характеристики полей и проверка светового конуса",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=causality_lean,
    )
