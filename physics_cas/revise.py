"""Revise a rejected response through a shared endpoint law and test its transfer."""

import json
from fractions import Fraction as Q

from . import lab
from .campaign_closure import variants
from .contrast import dot
from .latent import overlap
from .latent_fit import witness
from .latent_lp import group, prepare
from .revise_fit import optimize, recover
from .revise_models import basis, check, parse
from .revise_sparse import frontier, identify

FORMAT = "physics-cas/revise/1"


def fit(design, cases, key, proof, prior=None):
    base = tuple(x for x, _ in design.source.effects[key])
    m = len(base)
    if prior is not None:
        # Forecast names arrive later. Reuse the explicitly rechecked training
        # cells in the workflow, never the former grouping of formulas.
        result = {k: v for k, v in prior.items() if k != "sparse"}
        layer = result["layers"][result["chosen"]]
        cols = tuple(tuple(map(Q, col)) for col in layer["basis"])
        trained = recover(cases, base, cols, layer) if layer["status"] == "possible" else []
    else:
        layers = {}
        polynomials = {}
        maximal = basis([t.values for t in design.dictionary], m)
        for d in range(design.degree + 1):
            cols = basis([t.values for t in design.dictionary if sum(t.powers) <= d], m)
            if cols not in polynomials:
                name = "degree" + str(d)
                retain = design.frontier[1] if design.frontier and cols == maximal else Q(0)
                layer, cells = optimize(cases, base, cols, design.profile, proof, retain=retain)
                layers[name] = layer
                polynomials[cols] = (name, cells)
            name, trained = polynomials[cols]
        result = {
            "layers": layers,
            "chosen": name,
            "rank": len(cols),
            "potential_rank": len(design.potential),
        }
        if len(cols) == len(design.potential):
            result["potential"] = name
        else:
            layers["potential"], _ = optimize(cases, base, design.potential, design.profile, proof)
            result["potential"] = "potential"
        layers["independent"], _ = optimize(cases, base, design.unrestricted, design.profile, proof)
        if design.frontier:
            result["frontier"] = frontier(design, cols, cases, base, layers[name], proof)
    if trained:
        sparse = identify(design, cols, trained, key, proof)
        result["sparse"] = sparse
        if design.profile:
            result["profile_certified"] = all(
                dot(design.profile, cell.point[: design.source.n])
                and all(not dot(design.profile, map(Q, d[: design.source.n])) for d in directions)
                for cell, directions in zip(trained, sparse["directions"], strict=True)
            )
        if "prediction" in sparse and design.reading is not None:
            result.update(accept(sparse, design.reading))
    return result


def accept(sparse, reading):
    out = {}
    for field, name in (("prediction", "retained"), ("uniform", "uniform_retained")):
        out[name] = [
            i for i, family in enumerate(sparse["families"]) if overlap(family[field], *reading)
        ]
    return out


def study(spec, *, proof=None, prior=None):
    p = parse(spec)
    out = {
        "format": FORMAT,
        "input": spec,
        "rows": [r.name for r in p.source.rows],
        "library": [t.report() for t in p.dictionary],
        "checks": {k: c.report() for k, c in p.sections.items()},
    }
    for section in p.sections.values():
        if section.conflict:
            if proof:
                proof.exclusion(section.rows, section.conflict)
            return out | {"status": "inconsistent"}
        if proof:
            for v in section.points:
                proof.feasible(section.rows, v)
    cases = list(variants(p))
    out["background"] = []
    for variant, _ in cases:
        g = group(variant.source, (), "base")
        if proof:
            proof.blind(variant.source, g)
        out["background"].append(g)
        normal = witness(g)
        if normal is not None:
            if proof:
                from .synthesis_lean import _real

                proof.number(" + ".join(_real(abs(v)) for v in normal) + " = 1")
                for center, noise in prepare(variant.source, (), "base")[0]:
                    left = " + ".join(
                        f"{_real(v)} * {_real(u)}" for v, u in zip(center, normal, strict=True)
                    )
                    radius = sum(e * abs(dot(normal, f)) for f, e in noise)
                    proof.number(f"-({_real(radius)}) ≤ {left}")
                    proof.number(f"{left} ≤ {_real(radius)}")
            return out | {"status": "background"}
    results = {
        key: fit(p, cases, key, proof, prior["results"][key] if prior else None)
        for key in p.source.effects
    }
    out["results"] = results
    active = [k for k, v in results.items() if "sparse" in v]
    if p.future:
        tested = [k for k in active if k in p.responses]
        out["tested"] = tested
        if not tested:
            status = "no_forecast"
        elif p.reading is None:
            status = "forecast"
        else:
            status = "retained" if any(results[k]["retained"] for k in tested) else "refuted"
            out["uniform_status"] = (
                "retained" if any(results[k]["uniform_retained"] for k in tested) else "refuted"
            )
    elif not active:
        status = "excluded"
    else:
        status = (
            "unchanged" if any(results[k]["sparse"]["terms"] == 0 for k in active) else "revised"
        )
    return out | {"status": status}


def observe(parent, data):
    check(isinstance(data, dict))
    if parent["status"] in ("retained", "refuted"):
        check({"refit"} <= data.keys() <= {"refit", "frontier"} and data["refit"] is True)
        spec = parent["input"]
        f = spec["forecast"]
        name = f["name"]
        frame, vals = f["row"]
        table = spec["table"]
        rows = table["rows"] | {name: [frame, [spec["reading"] if v == "?" else v for v in vals]]}
        effects = {k: table["effects"][k] | {name: x} for k, x in f["responses"].items()}
        extended = {k: v for k, v in spec.items() if k not in ("forecast", "reading", "frontier")}
        if "frontier" in data:
            extended["frontier"] = data["frontier"]
        return study(
            extended
            | {
                "table": table | {"rows": rows, "effects": effects},
                "edges": spec["edges"] | {name: f["edge"]},
            }
        )
    if parent["status"] == "forecast":
        check(set(data) == {"reading"})
    else:
        check(parent["status"] in ("revised", "unchanged") and set(data) == {"forecast"})
    return study(parent["input"] | data, prior=parent)


def audit(report, *, proof=None):
    result = study(report["input"], proof=proof)
    check(lab.encode(report) == lab.encode(result), "Отчёт revise не воспроизводится")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    print("Статус", report["status"])
    if "uniform_status" in report:
        print("С прежним допуском", report["uniform_status"])
    for key, model in report.get("results", {}).items():
        print("Форма", key)
        for name, layer in model["layers"].items():
            if layer["status"] == "possible":
                print(name, f"{100 * float(Q(layer['minimum'])):.7g}%")
            else:
                print(name, layer["status"])
        if "sparse" in model:
            s = model["sparse"]
            print("Минимум слагаемых", s["terms"], "Формул", s["formula_count"])
            for family in s["families"][:5]:
                rec = next(f for f in family["faces"] if "sample" in f)
                equation = " + ".join(
                    f"({v})*{term}"
                    for term, v in zip(family["equations"][0], rec["sample"], strict=True)
                )
                print("Пример F =", equation or "0")
            if "frontier" in model:
                f = model["frontier"]
                print("Не более", f["terms"], "слагаемых", f.get("minimum", f["status"]))
            if "prediction" in s:
                print("Прогноз", s["prediction"])
                print("С прежним допуском", s["uniform"])
                if s["invisible"]:
                    print("Неограниченное продолжение вне минимальных формул", s["invisible"])


def main(argv):
    from . import revise_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "revise",
        "Пересмотр отклика через общую функцию состояний",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=revise_lean,
    )
