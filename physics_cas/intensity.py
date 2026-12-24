"""Find indistinguishable interactions and reconstruct laws without signed amplitudes."""

import json

from . import lab
from .intensity_laws import blind, check, settings
from .intensity_pairs import compile_pairs
from .intensity_series import experiment, grid, recover

FORMAT = "physics-cas/intensity/1"


def study(spec):
    check(isinstance(spec, dict))
    out = {"format": FORMAT, "input": spec}
    if "pairs" in spec:
        return out | {"objective": "pairs", **compile_pairs(spec)}
    if "spectra" in spec or "grid" in spec:
        return out | {"objective": "inverse", **recover(spec)}
    out.update(objective="blind", **blind(spec))
    if len(spec["masses2"]) >= out["required_masses"]["series"]:
        h, d, masses = settings(spec)
        lines = [[[str(t), len(ss)] for t, ss in grid(h, d, m)] for m in masses]
        out["plan"] = {"lines": lines, "readings": sum(n for rows in lines for _, n in rows)}
    return out


def observe(parent, data):
    check(isinstance(data, dict) and parent["objective"] == "blind")
    if set(data) in ({"grid"}, {"spectra"}):
        check("plan" in parent)
        return study({k: parent["input"][k] for k in ("spin", "degree", "masses2")} | data)
    if "branch" in data:
        return study(experiment(parent, data))
    check(set(data) == {"masses2"} and isinstance(data["masses2"], list) and data["masses2"])
    old = parent["input"]
    return study(old | {"masses2": old["masses2"] + data["masses2"]})


def audit(report):
    result = study(report["input"])
    check(lab.encode(report) == lab.encode(result), "Отчёт intensity не воспроизводится")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Результат", r["status"])
    if "first_weight" in r:
        print("Первый вес разности", r["first_weight"])
        print("Разделяющий опыт", r["next"])
    if "required_masses" in r:
        print("Минимум масс для единственности", r["required_masses"]["unique"])
        print("Масс для восстановления по ряду", r["required_masses"]["series"])
    if "plan" in r:
        print("Показаний на точной сетке", r["plan"]["readings"])
    if "law" in r:
        print("Ненулевые коэффициенты", r["law"])
    if "residual" in r:
        print("Несовместимый коэффициент", r["residual"])
    if "pairs" in r:
        print("Измерительных пар", len(r["pairs"]))


def main(argv):
    from . import intensity_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "intensity",
        "Поиск и восстановление законов по суммарным интенсивностям",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=intensity_lean,
    )
