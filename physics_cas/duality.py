"""Discover and test point transformations between radial wave equations."""

import json

from . import lab
from .duality_maps import Operator, check, search
from .duality_modes import family

FORMAT = "physics-cas/duality/1"


def study(spec):
    check(isinstance(spec, dict))
    out = {"format": FORMAT, "input": spec}
    if "pairs" in spec:
        out.update(family({k: v for k, v in spec.items() if k != "probe"}))
        if "probe" in spec:
            from .duality_scatter import probe

            raw = spec["probe"]
            check(isinstance(raw, dict) and isinstance(raw.get("pairs"), list))
            key = "_".join(map(str, raw["pairs"]))
            check(key in out["pairs"])
            targets = [v for v in out["pairs"][key] if v["source"]["branch"] == raw.get("branch")]
            check(len(targets) == 1, "Выберите одну найденную пару и её исходную ветвь")
            out["probe"] = probe(targets[0], raw)
    else:
        check(set(spec) == {"source", "target"})
        out.update(search(Operator.read(spec["source"]), Operator.read(spec["target"])))
    return out


def from_curved(parent, data):
    check(isinstance(data, dict) and set(data) <= {"pairs", "position"} and "pairs" in data)
    return study(data | {"background": parent["input"]})


def observe(parent, data):
    check(
        isinstance(data, dict)
        and set(data) == {"probe"}
        and "pairs" in parent
        and "probe" not in parent
    )
    return study(parent["input"] | data)


def audit(report):
    result = study(report["input"])
    check(lab.encode(result) == lab.encode(report), "Не воспроизводится отчёт duality")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if "pairs" in report:
        print("Восстановлено", report["recovery"]["selected"])
        for modes in report["pairs"].values():
            for row in modes:
                first, second = row["source"], row["target"]
                print(
                    first["branch"] + str(first["ell"]),
                    "→",
                    second["branch"] + str(second["ell"]),
                    "· t =",
                    row["t"],
                    "· Ω₁/Ω₂ =",
                    row["frequency_ratio"],
                )
        if "probe" in report:
            print("Численная проверка", report["probe"]["resonances"][-1])
    else:
        print(report["status"], report["scope"], report["direction"])
        for row in report["maps"]:
            print(row)


def main(argv):
    from . import duality_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "duality",
        "Поиск эквивалентных волновых уравнений",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=duality_lean,
    )
