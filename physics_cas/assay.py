"""Eliminate a common signed amplitude and synthesize discriminating compositions."""

import json
from decimal import ROUND_FLOOR, Decimal, localcontext
from fractions import Fraction as Q

from . import lab
from .assay_data import (
    DESIGNS,
    SIDES,
    catalog_pairs,
    check,
    compile_model,
    component,
    contrast,
    sparse,
)
from .assay_design import design, round_pair, triples
from .contrast import dot
from .dual_scale import minimize
from .levels_models import difference, number

FORMAT = "physics-cas/assay/1"


def observations(model, report):
    table = report["input"]["readings"]
    check(isinstance(table, list) and 1 <= len(table) <= 256)
    samples = {"ref": model.ref}
    for k, r in report["designs"].items():
        if "pair" in r:
            # Machine-generated rational weights need not fit the input digit cap.
            samples[k] = tuple(Q(r["weights"].get(i, 0)) for i in model.names)
    for r in report["rounded"]:
        samples["d" + str(r["parts"])] = difference(
            *(component(model.names, r["pair"][s]) for s in ("A", "B"))
        )
    entries = []
    for t in table:
        check(isinstance(t, list) and len(t) in (3, 4))
        if len(t) == 3:
            check(isinstance(t[0], str) and t[0] in samples)
            w = samples[t[0]]
        else:
            w = contrast(model.catalog, t[:2])
        lo, hi = map(number, t[-2:])
        check(lo <= hi)
        entries.append((w, lo, hi))
    return entries


def system(corners, sign, entries):
    rows = []
    for w, lo, hi in entries:
        coeff = tuple(sign * dot(w, c.values) for c in corners)
        rows.extend([((), coeff, 1, lo), ((), tuple(-a for a in coeff), 1, -hi)])
    return rows


def locate(model, entries, side, sign):
    """Use the cone over the actual box. A zero apex is a legitimate silent experiment."""
    corners = [c for c in model.corners if c.side == side]
    rows = system(corners, sign, entries)
    fit = minimize(rows, 0)
    A = sum(fit.weights)
    nz = [(p, c) for p, c in zip(fit.weights, corners, strict=True) if p]
    x = (
        tuple(sum(p * c.point[j] for p, c in nz) / A for j in range(len(model.parameters)))
        if A
        else corners[0].point
    )
    values = model.evaluate(x)
    check(all(dot(a, fit.weights) + fit.scale >= b for _, a, _, b in rows))
    check(
        max(
            [Q(0)]
            + [y - sign * A * dot(w, values) for w, y, _ in entries]
            + [sign * A * dot(w, values) - y for w, _, y in entries]
        )
        == fit.scale
    )
    return {
        "side": side,
        "sign": sign,
        "extra": str(fit.scale),
        "amplitude": str(sign * A),
        "point": list(map(str, x)),
        "weights": sparse(map(str, range(len(corners))), fit.weights),
        "prices": {str(i): str(p) for i, p in fit.prices.items()},
    }


def open_bands(model, report):
    entries = observations(model, report)
    fits = [locate(model, entries, side, sign) for side in SIDES for sign in (1, -1)]
    alive = [k for k in SIDES if any(f["side"] == k and Q(f["extra"]) == 0 for f in fits)]
    silent = all(a <= 0 <= b for _, a, b in entries)
    if silent:
        status = "silent"
    elif len(alive) == 1:
        status = alive[0]
    else:
        status = "both" if alive else "excluded"
    return {"status": status, "fits": fits, "possible": alive}


def study(data):
    model = compile_model(data)
    plans = {k: design(model, k) for k in DESIGNS}
    sign = plans["sign"]
    rounded = [round_pair(model, sign, n) for n in model.rounding] if "pair" in sign else []
    pairs = catalog_pairs(model)
    report = {
        "format": FORMAT,
        "input": data,
        "names": list(model.names),
        "corners": len(model.corners),
        "minimum": str(min(c.base for c in model.corners)),
        "designs": plans,
        "rounded": rounded,
        "pairs": pairs,
        "separated": sum(Q(t["distance"]) > 0 for t in pairs),
        "status": "separated" if Q(sign["value"]) else "overlap",
    }
    if model.triples:
        report["triples"] = triples(model, data["reference"])
    if "readings" in data:
        report |= open_bands(model, report)
    return report


def observe(report, extra):
    check(
        report.get("format") == FORMAT
        and "readings" not in report["input"]
        and isinstance(extra, dict)
        and extra.keys() == {"readings"}
    )
    return study(report["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Расчёт состава или показаний не совпал")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def short(s):
    q = Q(s)
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 8, ROUND_FLOOR
        return str(Decimal(q.numerator) / Decimal(q.denominator))


def summary(r):
    print("Итог", r["status"])
    print("Разделяют с опорной парой", r["separated"], "из", len(r["pairs"]))
    if r["separated"]:
        p = r["pairs"][0]
        print("Лучшая готовая пара", *p["pair"], "порог ошибки", short(p["noise"]))
    if "triples" in r:
        v = r["triples"]
        print("Троек с разделением", v["separated"], "из", v["count"])
        if v["separated"]:
            print("Лучшие дополнительные пары", *v["pairs"][1:], "порог", short(v["noise"]))
    sign = r["designs"]["sign"]
    if "pair" in sign:
        print("Гарантированный модуль отношения от", short(sign["value"]))
        for k, a in sign["pair"].items():
            print(k, " ".join(f"{j}={short(v)}" for j, v in a.items()))
    if r["designs"]["raw"]["bias"]["stable"]:
        print("Порог поправки к веществу", short(r["designs"]["raw"]["bias"]["radius"]))
    for t in r.get("fits", []):
        print(t["side"], t["sign"], "расширение полос", short(t["extra"]))


def main(argv):
    from . import assay_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "assay",
        "Различение двух моделей с неизвестной общей амплитудой",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=assay_lean,
    )
