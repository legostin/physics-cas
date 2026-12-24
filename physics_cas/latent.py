"""Discover common latent directions and test external response patterns."""

import json
from fractions import Fraction as Q

from . import lab
from .latent_fit import search
from .latent_models import band, check, read

FORMAT = "physics-cas/latent/1"


def study(spec):
    p = read(spec)
    mode = "rank"
    if p.missing:
        mode = "predict"
    elif p.profile:
        mode = "coupling"
    elif p.anchor:
        mode = "ratio" if p.target else "radius"
    return {"format": FORMAT, "input": spec, "objective": mode, **search(p)}


def overlap(spans, y, e):
    return any((a is None or Q(a) <= y + e) and (b is None or Q(b) >= y - e) for a, b in spans)


def observe(parent, data):
    if parent["objective"] == "rank":
        check(
            isinstance(data, dict)
            and set(data) == {"profile", "target"}
            and len(parent.get("minimal", [])) == 1,
            "Для калибровки нужен единственный минимальный набор",
        )
        chosen = parent["minimal"][0]
        check(data["target"] in chosen)
        return study(parent["input"] | data | {"always": chosen, "terms": 0})
    check(isinstance(data, dict) and parent["objective"] == "predict" and set(data) == {"reading"})
    spec = parent["input"]
    y, e = band(data["reading"])
    key, j, _ = read(spec).missing
    rows = spec["rows"].copy()
    frame, entries = rows[key]
    entries = entries.copy()
    entries[j] = data["reading"]
    rows[key] = [frame, entries]
    next_report = study(spec | {"rows": rows})
    for t, v in zip(parent["trials"], next_report["trials"], strict=True):
        check(
            t["effects"] == v["effects"]
            and overlap(t.get("ranges", []), y, e) == (v["status"] == "possible"),
            "Прогноз расходится с повторной проверкой",
        )
    return next_report


def audit(report):
    result = study(report["input"])
    check(lab.encode(report) == lab.encode(result), "Отчёт latent не воспроизводится")
    return result


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Результат", r["status"])
    print("Проверено наборов", len(r["trials"]))
    if "minimal" in r:
        print("Минимальные наборы", r["minimal"])
    if "ranges" in r:
        print("Диапазоны", r["ranges"])
    if "radius" in r:
        print("Минимальная относительная поправка", r["radius"])


def main(argv):
    from . import latent_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "latent",
        "Скрытые общие механизмы и проверка предсказаний",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=latent_lean,
    )
