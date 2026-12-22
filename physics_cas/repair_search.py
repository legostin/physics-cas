"""Prove minimum correction size, predict on held-out rows and audit without LP."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

from . import repair_fit as lp
from .contrast import dot
from .repair_models import check, read

FORMAT = "physics-cas/repair/1"


def trial(p, ids, info, saved=None):
    lp.validate_fit(p.train, ids, info)
    check("conflict" not in info)
    form = [p.terms[i].show(p.names) for i in ids]
    predicted = []
    intervals = []
    c = list(map(Q, info["point"]))
    for j in range(len(ids)):
        unit = tuple(Q(int(i == j)) for i in range(len(ids)))
        proof = (
            lp.bounds(p.train, ids, unit) if saved is None else saved["coefficients"][j]["proof"]
        )
        lp.validate_bounds(p.train, ids, unit, proof)
        l, h = lp.endpoints(proof)
        check(l > 0 or h < 0, "В ответе найдено лишнее слагаемое")
        intervals.append({"range": [str(l), str(h)], "proof": proof})
    for i, r in enumerate(p.test):
        target = lp.restrict(r.row, ids)
        proof = (
            lp.bounds(p.train, ids, target) if saved is None else saved["predictions"][i]["proof"]
        )
        lp.validate_bounds(p.train, ids, target, proof)
        l, h = lp.endpoints(proof)
        x = dot(c, target)
        predicted.append(
            {
                "name": r.name,
                "range": [str(l + r.fixed), str(h + r.fixed)],
                "observed": None if r.y is None else [str(r.y - r.width), str(r.y + r.width)],
                "frozen": str(x + r.fixed),
                "hits": None if r.y is None else abs(x - r.residual) <= r.width,
                "possible": None
                if r.y is None
                else l <= r.residual + r.width and h >= r.residual - r.width,
                "proof": proof,
            }
        )
    joint = None
    if measured := tuple(r for r in p.test if r.y is not None):
        rows = p.train + measured
        joint = lp.fit(rows, ids) if saved is None else saved["joint"]
        lp.validate_fit(rows, ids, joint)
    return {
        "ids": list(ids),
        "terms": form,
        "training": info,
        "coefficients": intervals,
        "predictions": predicted,
        "hits": sum(pr["hits"] is True for pr in predicted),
        "joint": joint,
    }


def design(p, models):
    """Worst number of surviving minimal supports for a single measurement.
    Closed intervals can attain maximum overlap at a left endpoint.
    """
    options = {}
    if len(models) > 1:
        for i, r in enumerate(p.test):
            bands = []
            for m in models:
                lo, hi = map(Q, m["predictions"][i]["range"])
                bands.append((lo - r.width, hi + r.width))
            events = sorted((v, kind) for a, b in bands for v, kind in ((a, 0), (b, 1)))
            count = worst = 0
            for x, kind in events:
                count += 1 if not kind else -1
                if count > worst:
                    worst = count
                    at = x
            options[r.name] = {
                "worst": worst,
                "at": str(at),
                "survivors": [j for j, (a, b) in enumerate(bands) if a <= at <= b],
            }
    selected = min(options, key=lambda name: options[name]["worst"], default=None)
    if selected and options[selected]["worst"] == len(models):
        selected = None
    return {"selected": selected, "options": options}


def run(spec, saved=None):
    return search(spec, read(spec), saved)


def search(spec, p, saved=None):
    """Sparse search shared by dimensioned repairs and propagated ODE channels."""
    indices = tuple(range(len(p.terms)))
    direct = lp.fit(p.train, ()) if saved is None else saved["initial"]
    lp.validate_fit(p.train, (), direct)
    # A separating contrast for every column except j requires j in every
    # repair even if all the other coefficients were allowed to vary.
    forced = {}
    if saved is not None:
        for key, value in saved["forced"].items():
            j = int(key)
            check(j in indices and str(j) == key)
            w = lp.validate_conflict(p.train, [i for i in indices if i != j], value)
            check(lp.column(p.train, w, j))
            forced[j] = value
    elif "conflict" in direct and len(indices) <= 40:
        for j in indices:
            w, _ = lp.eliminate(p.train, [i for i in indices if i != j])
            if w and lp.column(p.train, w, j):
                forced[j] = lp.pack(w)

    remaining = [i for i in indices if i not in forced]
    accepted = []
    if saved is not None:
        by_id = {tuple(entry["ids"]): entry for entry in saved["models"]}
    costs = []
    conflicts = []
    covers = []
    work = 0
    minimum = None
    for size in range(min(p.budget, len(indices)) + 1):
        tested = skipped = 0
        count = comb(len(indices), size)
        slots = size - len(forced)
        if slots >= 0:
            work += comb(len(remaining), slots)
            check(work <= 50000, "Больше 50000 вариантов после исключений. Сузьте степени")
            for extra in combinations(remaining, slots):
                ids = tuple(sorted((*forced, *extra)))
                if any(mask.issuperset(ids) for mask in covers):
                    skipped += 1
                    continue
                tested += 1
                if saved is not None:
                    entry = by_id.get(ids)
                    if entry is None:
                        item = saved["conflicts"][len(conflicts)]
                        check(item["ids"] == list(ids))
                        info = {"conflict": item["weights"]}
                    else:
                        info = entry["training"]
                else:
                    entry = None
                    info = lp.fit(p.train, ids) if ids else direct
                if "conflict" in info:
                    w = lp.validate_conflict(p.train, ids, info["conflict"])
                    mask = lp.zero_columns(p.train, w)
                    conflicts.append({"ids": list(ids), "weights": info["conflict"]})
                    if len(mask) > size:
                        covers.append(mask)
                else:
                    check(len(accepted) < 256, "Больше 256 минимальных решений")
                    accepted.append(trial(p, ids, info, entry))

        costs.append(
            {
                "terms": size,
                "total": count,
                "forced_out": count - tested - skipped,
                "covered": skipped,
                "tested": tested,
                "accepted": len(accepted),
            }
        )
        if accepted:
            minimum = size
            break
    accepted.sort(key=lambda entry: (Q(entry["training"]["scale"]), entry["ids"]))
    return {
        "format": FORMAT,
        "input": spec,
        "library": [t.show(p.names) for t in p.terms],
        "rows": [r.name for r in p.train],
        "initial": direct,
        "forced": {str(i): v for i, v in forced.items()},
        "plan": design(p, accepted),
        "minimum": minimum,
        "search": costs,
        "conflicts": conflicts,
        "models": accepted,
    }
