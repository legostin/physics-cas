"""One-loop curvature of periodic massless modes on a rectangular torus."""

import json
from copy import deepcopy
from decimal import ROUND_CEILING, Decimal, localcontext
from fractions import Fraction as Q
from itertools import product

from . import lab, torus, vacuum
from .casimir_bounds import enclose, unpack
from .casimir_masses import compare
from .casimir_phases import classify, orient
from .casimir_profiles import Block, torus_blocks
from .casimir_shells import check
from .levels_models import number
from .shield_fourier import Group
from .vacuum_series import Box

FORMAT = "physics-cas/casimir/1"


def profiles(spec):
    base = {"domain", "cut", "depth"}
    if "sector" in spec:
        base.add("sector")
    if "source" not in spec:
        check(spec.keys() == base | {"scale_sq", "blocks"})
        y = number(spec["scale_sq"])
        rows = spec["blocks"]
        check(isinstance(rows, list) and 1 <= len(rows) <= 16)
        return tuple(Block.parse(b, y) for b in rows), y, None, None
    check(spec.keys() == base | {"source", "phases"})
    inp = spec["source"]
    parent = torus.study(inp)
    blocks = torus_blocks(parent)
    check(spec["phases"] in ("fixed", "all"))
    if spec["phases"] == "all":
        check(
            len(blocks) == 2 and blocks[1].group.order == 5,
            "Для полного теста фаз нужна дополнительная пятёрка",
        )
    allowed = None
    demand = None
    if "sector" in spec:
        check(isinstance(spec["sector"], dict))
        check(spec["sector"].get("scheme") == inp["scheme"])
        if "source" in inp:
            z = vacuum.study(inp["source"])
            allowed = (Group.parse(inp["scheme"]), unpack(z["coupling"]))
            if z["demand"] is not None:
                demand = Q(z["demand"])
    return blocks, number(inp["scale_sq"]), allowed, demand


def study(spec):
    check(isinstance(spec, dict))
    blocks, y, allowed, demand = profiles(spec)
    check(spec["domain"] in ("point", "range") and y > 0)
    x = Box(y if spec["domain"] == "point" else Q(0), y)
    cut = spec["cut"]
    depth = spec["depth"]
    sweep = spec.get("phases") == "all"
    choices = list(product((1, -1), repeat=2)) if sweep else [(1, 1)]
    results = {}
    for signs in choices:
        actual = orient(blocks, signs) if sweep else blocks
        loop = enclose(actual, x, cut, depth)
        row = {"loop": loop, "verdict": loop["matrix"]["status"]}
        if "sector" in spec:
            q = compare(loop, spec["sector"], x, allowed, demand)
            test = q["clock"]["test"]
            if test == "unstable":
                test = q["total"]["status"]
            if q.get("outside") and test == "open":
                test = "excluded"
            row.update(comparison=q, verdict=test)
        key = "".join("p" if s == 1 else "m" for s in signs) if sweep else "fixed"
        results[key] = row
    data = {
        "format": FORMAT,
        "input": deepcopy(spec),
        "blocks": [b.record() for b in blocks],
        "scale_sq": x.record(),
        "branches": results,
    }
    if not sweep:
        return data | {"status": results["fixed"]["verdict"]}
    check(
        "sector" not in spec
        or (spec["sector"]["count"] != 0 and number(spec["sector"]["ratio"]) > 0),
        "При точной компенсации эти фазы свободны",
    )
    phases = classify(blocks, x, cut, depth)
    failed = {"maximum", "negative", "saddle", "clock", "excluded"}
    ruled = phases["complete"] and all(r["verdict"] in failed for r in results.values())
    if phases["complete"] and all("upper" in q.get("comparison", {}) for q in results.values()):
        phases["upper"] = str(max(Q(q["comparison"]["upper"]) for q in results.values()))
    return data | {"stationary": phases, "status": "excluded" if ruled else "unresolved"}


def observe(parent, extra):
    check(parent.get("format") == FORMAT and isinstance(extra, dict) and len(extra) == 1)
    inp = parent["input"]
    if extra.keys() <= {"count", "ratio", "coupling"}:
        check("sector" in inp)
        return study(inp | {"sector": inp["sector"] | extra})
    check(extra.keys() <= {"cut", "domain", "depth", "phases"})
    return study(inp | extra)


def generate(parent, spec):
    check(parent.get("format") == torus.FORMAT and isinstance(spec, dict) and "source" not in spec)
    return study({"source": parent["input"]} | spec)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(report) == lab.encode(r), "Не воспроизводятся оценки спектральной суммы")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def display_upper(value):
    q = Q(value)
    with localcontext() as ctx:
        ctx.prec = 8
        ctx.rounding = ROUND_CEILING
        return str(Decimal(q.numerator) / Decimal(q.denominator))


def summary(r):
    print("Итог", r["status"])
    for k, d in sorted(r["branches"].items()):
        t = d["loop"]
        print(k, "окружностей", t["dimension"], "вклад одного скаляра", t["matrix"]["status"])
        if "comparison" in d:
            q = d["comparison"]
            print("Полная кривизна", q["total"]["status"], "тест", q["clock"]["test"])
            if "upper" in q:
                print("Необходимая верхняя граница M/H", display_upper(q["upper"]))
    if "stationary" in r:
        print("Полнота перебора фаз", r["stationary"]["complete"])
        if "upper" in r["stationary"]:
            print("Граница для всех фаз", display_upper(r["stationary"]["upper"]))


def main(argv):
    from . import casimir_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "casimir",
        "Спектральные суммы и проверка кривизны вакуума",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=casimir_lean,
    )
