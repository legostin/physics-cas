"""Discover affine symmetries of observation maps and plan tests of a shared force law."""

import json

from . import lab, orbit_algebra, orbit_bands, orbit_design, orbit_release, orbit_signs
from .coherence import equation, updated
from .orbit_action import synthesize
from .orbit_fiber import infer
from .orbit_models import check, parse

FORMAT = "physics-cas/orbit/1"


def study(spec, *, proof=None):
    p = parse(spec)
    plans = list(p.plans())
    check(len(plans) <= 512, "Для orbit оставьте не более 512 планов")
    algebra, basis = orbit_algebra.analyze(p, plans, proof)
    out = {
        "format": FORMAT,
        "input": spec,
        "variables": list(map(str, p.variables)),
        "functions": {k: str(v) for k, v in p.functions.items()},
        "affine": algebra,
        "plans": plans,
    }
    out["signs"] = orbit_signs.analyze(p, plans, proof)
    if p.table:
        out["charges"] = {k: str(v) for k, v in p.sources.items()}
        if p.shifts:
            out["release"] = orbit_release.analyze(p, spec, proof)
        if len(p.sources) == 2:
            out.update(orbit_design.analyze(p, plans, proof))
        if "exact" in spec:
            out["inverse"] = infer(p, spec["exact"], spec.get("tested"), proof)
        if "bands" in spec:
            out["intervals"] = orbit_bands.infer(
                p, spec["bands"], spec.get("tested"), proof, spec.get("repeat")
            )
        if "seed" in spec:
            out["actions"] = synthesize(p, spec["seed"], basis, proof)
    return out


def observe(parent, data):
    spec = parent["input"]
    check(isinstance(data, dict))
    if "coupled" in spec:
        if data.keys() == {"more"}:
            kind = "exact" if "exact" in spec else "bands"
            extra = data["more"]
            check(
                kind in spec
                and not {"repeat", "tested"} & spec.keys()
                and isinstance(extra, dict)
                and extra
                and extra.keys() <= parse(spec).table.probes.keys() - spec[kind].keys(),
                "Добавлять можно только ещё не прочитанные пробы",
            )
            return study(spec | {kind: spec[kind] | extra})
        if "release" in data:
            check(not {"seed", "tested", "release", "repeat"} & spec.keys())
            check(data.keys() <= {"release", "bands", "exact"} and not data.keys() & spec.keys())
            return study(spec | data)
        if "bands" in spec:
            check("tested" not in spec and parent["intervals"]["status"] == "forecast")
            if set(data) == {"tested"}:
                return study(spec | data)
            return study(orbit_bands.update(spec, parse(spec), data))
        if "exact" in spec:
            check(
                set(data) == {"tested"}
                and "tested" not in spec
                and data["tested"]
                and parent["inverse"]["status"] == "forecast"
            )
            return study(spec | data)
        if set(data) == {"exact"} or {"bands"} <= data.keys() <= {"bands", "repeat"}:
            return study(spec | data)
        check(set(data) == {"readings"} and isinstance(data["readings"], dict))
        c = spec["coupled"]
        return study(spec | {"coupled": c | {"table": updated(c["table"], data)}})
    check(set(data) == {"add"} and isinstance(data["add"], list) and data["add"])
    p = parse(spec)
    add = data["add"]
    check(set(add) <= set(p.probes) and len(set(add)) == len(add))
    cost = sum(p.costs[k] for k in add)
    check(cost <= p.budget, "Превышен бюджет")
    probes = spec["probes"].copy()
    obs = spec["observations"] | {k: probes.pop(k) for k in add}
    return study(
        spec
        | {
            "observations": obs,
            "probes": probes,
            "budget": p.budget - cost,
            "costs": {k: p.costs[k] for k in probes},
        }
    )


def audit(report, *, proof=None):
    r = study(report["input"], proof=proof)
    check(lab.encode(report) == lab.encode(r), "Отчёт orbit не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    from .calibrate import display

    a = report["affine"]
    print(
        "Размерность алгебры",
        a["initial"]["dimension"],
        "со всеми пробами",
        a["with_probes"]["dimension"],
    )
    for field in a["initial"]["generators"]:
        formula = ", ".join(f"{k}' = {x}" for k, x in field["field"].items())
        print(
            "Генератор",
            formula
            if len(formula) <= 200
            else "по переменным " + ", ".join(field["field"]) + " · полная формула в JSON",
        )
    print("Пробы против аффинных симметрий", report["plans"][a["optimal"][0]]["add"])
    for flip in report["signs"]["with_probes"]:
        if flip["changed"]:
            print("Даже со всеми пробами смена знаков", flip["negate"], "меняет", flip["changed"])
    if "actions" in report:
        for w in report["actions"]["alternatives"]:
            print("Шаг", w["step"], "изменились", w["changed"])
    if "inverse" in report:
        inv = report["inverse"]
        print("По точным показаниям", inv["status"])
        for k, ranges in inv.get("ranges", {}).items():
            for item in ranges:
                lo, hi = item["ends"]
                left, right = item["closed"]
                print(
                    k,
                    ("[" if left else "(")
                    + (display(lo) if lo else "-∞")
                    + ", "
                    + (display(hi) if hi else "+∞")
                    + ("]" if right else ")"),
                )
        for k, res in inv.get("resolution", {}).items():
            key = res["best"]
            trial = res["probes"][key]
            print(
                k,
                key,
                "порог полуширины",
                display(trial["threshold"]),
                "радиус",
                display(trial["radius"]),
            )
    if "intervals" in report:
        orbit_bands.summary(report["intervals"])
    if "release" in report:
        orbit_release.summary(report["release"], report.get("intervals", report.get("inverse", {})))
    if "generic" in report and "inverse" not in report and "intervals" not in report:
        for r in report["generic"]["proposed"].values():
            print("Связь для общего положения", equation(r))
        m = report["minimax"]
        best = m["selected"]
        print(
            "Гарантия при известных центрах"
            if m["fixed_centers"]
            else "Гарантия для произвольных центров",
            best["add"],
            "радиус",
            display(best["worst"]) if best["worst"] else "∞",
        )


def main(argv):
    from . import orbit_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "orbit",
        "Поиск симметрий параметров и проверка общего закона источников",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=orbit_lean,
    )
