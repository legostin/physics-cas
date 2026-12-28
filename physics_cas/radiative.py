"""Search for admissible geometries when a tower supplies the two masses."""

import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import islice

from . import lab, torus, vacuum
from .casimir_bounds import unpack
from .casimir_masses import vacuum_matrix
from .casimir_shells import check, relative
from .levels_models import number
from .radiative_matrix import evaluate
from .radiative_orbits import candidates
from .radiative_phases import classify
from .shield_fourier import Group
from .vacuum_series import Box

FORMAT = "physics-cas/radiative/1"


def interval(t):
    check(isinstance(t, list) and len(t) == 2)
    return Box(*map(number, t))


def setup(spec):
    required = {"source", "scale", "weight", "sign", "extra", "winding", "cut", "depth"}
    check(isinstance(spec, dict) and required <= spec.keys() <= required | {"pick"})
    source = spec["source"]
    parent = torus.study(source)
    check(
        "sectors" in parent and not parent["missing"], "Нужны импульсные массы и продукты радиусов"
    )
    g = Group.parse(source["scheme"])
    cap, w, sign, cut, depth = (spec[k] for k in ("extra", "winding", "sign", "cut", "depth"))
    check(all(type(k) is int for k in (cap, w, sign, cut, depth)))
    check(5 <= cap <= 20 and 1 <= w <= 12 and sign in (-1, 1))
    check(max(16, cap + g.order) <= cut <= 192 and 0 <= depth <= 6)
    scale, weight = map(interval, (spec["scale"], spec["weight"]))
    check(
        scale.lo >= 0 and scale.hi > 0 and scale.hi**2 <= min(Q(1, 400), number(source["scale_sq"]))
    )
    check(0 <= weight.lo <= weight.hi <= 10**64)
    x = scale.power(2)
    check(g.order * x.hi < 8)
    if "pick" in spec:
        pick = spec["pick"]
        check(isinstance(pick, list) and len(pick) in (8, 9) and all(type(t) is int for t in pick))
    demand = background = None
    if "source" in source:
        prior = vacuum.study(source["source"])
        if prior["demand"] is not None:
            demand = Q(prior["demand"])
        if weight.hi:
            background = vacuum_matrix(g, unpack(prior["coupling"]), x)
            for e in background:
                e["curvature"] = relative(weight * unpack(e["curvature"])).record()
    check(not weight.hi or background is not None, "Для добавки из 083 нужен исходный расчёт")
    return parent, g, x, background, demand


def study(spec):
    parent, g, x, background, demand = setup(spec)
    choices = candidates(g, spec["extra"], spec["winding"], spec.get("pick"))
    selection = list(islice(choices, 257))
    if "pick" in spec:
        check(len(selection) == 1, "Проверьте код и представителя класса ориентаций")
    check(len(selection) <= 256, "Уменьшите границу или выберите одну геометрию")
    rows = []
    stationary = {}
    for d, blocks in selection:
        n = sum(b.group.order for b in blocks)
        shape = tuple(d["id"][:-2])
        if shape not in stationary:
            stationary[shape] = {"shape": list(shape)} | classify(
                blocks, x, spec["cut"], spec["depth"]
            )
        out = evaluate(
            blocks, x, spec["cut"], spec["depth"], background, spec["sign"], demand, "pick" in spec
        )
        row = d | {"dimension": n, "blocks": [b.record() for b in blocks]} | out
        rows.append(row)
    counts = Counter(r["verdict"] for r in rows)
    good = [r for r in rows if r["verdict"] in ("passes", "stable")]
    covered = bool(rows) and "pick" not in spec and all(s["complete"] for s in stationary.values())
    pending = counts["open"] or ("pick" not in spec and not covered)
    status = "candidate" if good else "empty" if not rows else "open" if pending else "excluded"
    first = min((r["dimension"] for r in good), default=None)
    proven = (
        covered
        and first is not None
        and not any(r["dimension"] < first and r["verdict"] == "open" for r in rows)
    )
    return {
        "format": FORMAT,
        "input": deepcopy(spec),
        "sectors": parent["sectors"],
        "demand": str(demand) if demand is not None else None,
        "background": background,
        "shapes": len(stationary),
        "stationary": list(stationary.values()),
        "all_phases": covered,
        "from_flips": sum(bool(r["sign_flips"]) for r in rows),
        "counts": dict(sorted(counts.items())),
        "first": first,
        "minimum": first if proven else None,
        "rows": rows,
        "status": status,
    }


def generate(parent, request):
    check(
        parent.get("format") == torus.FORMAT
        and isinstance(request, dict)
        and "source" not in request
    )
    return study(request | {"source": parent["input"]})


def observe(parent, extra):
    check(parent.get("format") == FORMAT and isinstance(extra, dict) and extra)
    check("source" not in extra)
    return study(parent["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(report) == lab.encode(r), "Не воспроизводится поиск геометрий")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Итог", r["status"], "геометрий", r["shapes"], "классов", len(r["rows"]))
    print("Распределение", r["counts"])
    print("Проверены все сдвиги фаз", r["all_phases"])
    if r["first"] is not None:
        print("Минимум окружностей среди прошедших", r["first"])
    for t in r["rows"]:
        if t["verdict"] in ("passes", "stable") or len(r["rows"]) == 1:
            print(t["verdict"], "окружностей", t["dimension"], "код", t["id"])


def main(argv):
    from . import radiative_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "radiative",
        "Поиск геометрий с квантовым источником масс",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=radiative_lean,
    )
