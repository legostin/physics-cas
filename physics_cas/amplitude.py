"""Generate four-point amplitudes, test factorizations and plan helicity experiments."""

import json
from fractions import Fraction as Q

from . import lab
from .amplitude_copy import from_basis, lift
from .amplitude_search import check, search
from .bridge_models import num

FORMAT = "physics-cas/amplitude/1"


def study(spec):
    check(isinstance(spec, dict))
    report = {"format": FORMAT, "input": spec}
    if "measurements" in spec:
        from .amplitude_copy import screen

        return report | {"objective": "measurements", **screen(spec)}
    if "gravity" in spec:
        return report | {"objective": "factor", **lift(spec)}
    out, _ = search(spec)
    return report | {"objective": "poles", **out}


def observe(parent, data):
    check(isinstance(data, dict))
    spec = parent["input"]
    if parent["objective"] == "factor":
        check(set(data) == {"masses2"} and isinstance(data["masses2"], list) and data["masses2"])
        check(spec.get("masses2"))
        return study(spec | {"masses2": spec["masses2"] + data["masses2"]})
    check(parent["status"] == "found")
    if "shadow" in data:
        check(set(data) <= {"shadow", "scale", "mixed"})
        name = data["shadow"]
        partners = parent["four_dimensional"]["shadows"]
        check(isinstance(name, str) and name in partners)
        scale = num(data.get("scale", "1"))
        check(scale != 0)
        weights = {k: str(scale * Q(v)) for k, v in partners[name].items()}
        data = {"weights": weights, "mixed": data.get("mixed", True)}
    if "weights" in data:
        _, terms = search(spec)
        return study(from_basis(spec, terms, data))
    check(set(data) == {"probes"} and isinstance(data["probes"], dict) and data["probes"])
    old = spec.get("probes", {})
    check(not old.keys() & data["probes"].keys())
    return study(spec | {"probes": old | data["probes"]})


def samples(parent, settings):
    from .repair_models import Band
    from .resilient_models import Sample

    r = study(parent)
    check("probes" in r and isinstance(settings, dict) and settings.keys() == r["probes"].keys())
    names = r["four_dimensional"]["independent"]
    terms = [r["basis"][k] for k in names]
    menu = []

    for name, row in sorted(r["probes"].items()):
        raw = settings[name]
        check(isinstance(raw, list) and len(raw) == 3)
        group, error, cost = raw
        band = Band(name, tuple(map(Q, row["row"])), Q(row["base"]), None, num(error))
        menu.append(Sample(group, band, cost))
    return names, terms, [], menu, {}


def audit(report):
    result = study(report["input"])
    check(lab.encode(report) == lab.encode(result), "Не совпадают уравнения или решения amplitude")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Результат", r["status"])
    if r["objective"] in ("factor", "measurements"):
        if "witness" in r:
            print("Множители", r["witness"])
        return
    for t in r["trials"]:
        print(
            "Порядок полюса",
            t["pole"],
            "столбцов",
            t["columns"],
            "параметров",
            t.get("dimension", "несовместимо"),
        )
    if "numerator" in r:
        print("Числитель", r["numerator"])
        print("Знаменатель", r["denominator"])
        print("Направления в четырёх измерениях", *r["four_dimensional"]["independent"])


def main(argv):
    from . import amplitude_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "amplitude",
        "Синтез амплитуд и поиск связей между взаимодействиями",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=amplitude_lean,
    )
