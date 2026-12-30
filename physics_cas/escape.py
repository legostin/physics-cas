"""Search for shrinking cycles and certify compensating terms on rectangular tori."""

import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q

from . import lab, valley
from .casimir_shells import check
from .escape_bounds import threshold
from .escape_game import flux, powers
from .levels_models import number

FORMAT = "physics-cas/escape/1"


def catalogue(s):
    check(set(s) == {"mode", "source", "cut", "offset", "price"})
    offset = s["offset"]
    check(type(offset) is int and -8 <= offset <= 32)
    parent = valley.study(s["source"])
    check("samples" in parent and parent["status"] == "built")
    dims = Counter(x["chart"]["radii"] for x in parent["samples"])
    price = number(s["price"])
    groups = []
    counts = Counter()
    for n, count in sorted(dims.items()):
        z = threshold(n, n + 4, s["cut"], price, Q(n + 4 + offset))
        counts[z["status"]] += count
        degrees = Counter(
            str(parent["forms"][entry["form"]]["well"]["degree"])
            for entry in parent["samples"]
            if entry["chart"]["radii"] == n
        )
        groups.append({"count": count, "degrees": dict(degrees), **z})
    return {
        "groups": groups,
        "outcome": dict(counts),
        "status": next(iter(counts)) if len(counts) == 1 else "mixed",
    }


def study(s):
    check(isinstance(s, dict) and isinstance(s.get("mode"), str))
    if s["mode"] == "catalogue":
        r = catalogue(s)
    elif s["mode"] == "powers":
        r = powers(s)
    elif s["mode"] == "flux":
        check(set(s) == {"mode", "n", "power", "size", "strength"})
        r = flux(s["n"], s["size"], s["power"], number(s["strength"]))
    else:
        check(s["mode"] == "threshold" and set(s) == {"mode", "n", "power", "cut", "price", "rate"})
        r = threshold(s["n"], s["power"], s["cut"], number(s["price"]), number(s["rate"]))
    return {"format": FORMAT, "input": deepcopy(s)} | deepcopy(r)


def generate(z, extra):
    check(isinstance(extra, dict) and set(extra) == {"offset", "price", "cut"})
    src = valley.audit(z)
    return study({"mode": "catalogue", "source": src["input"], **extra})


def observe(z, extra):
    check(isinstance(extra, dict) and extra and not extra.keys() & {"mode", "source"})
    return study(audit(z)["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report))
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Сжатие окружностей", r["status"])
    if "groups" in r:
        print("По профилям", r["outcome"])
    for a in r.get("groups", [r]):
        print("Размерность", a["n"], "показатель добавки", a["rate"])
        if "critical" in a:
            print("Порог для одинаковых коэффициентов при равных показателях", *a["critical"])
        if "ray" in a:
            print("Достаточно сжать окружностей", a["ray"]["shrinking"])
        if "facets" in a:
            print(
                "Наименее защищённое направление",
                *a.get("ray", a["facets"][a["axis"]])["direction"],
            )
        if "critical_power" in a:
            print("Граница по показателю на подмножество", a["critical_power"])


def main(argv):
    from . import escape_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "escape",
        "Проверить ограниченность энергии фиксированного объёма",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=escape_lean,
    )
