"""Generate pure mixed-response directions by varying two mirror coordinates independently."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from .contrast import dot
from .levels_models import number
from .mirror_models import parse


def check(valid, message="Проверьте исходную модель зеркальных пар"):
    if not valid:
        raise ValueError(message)


def assignments(sectors, rules):
    # For each sector the two copies wrap mirrored subsets of the same
    # circles.  Keep a zero response on either axis but a nonzero cross term.
    options = ((0, 0), (1, 1), (-1, 1), (0, 2))
    selected = {}
    count = 0
    for tracks in product(rules, repeat=2):
        allowed = []
        for (p, m), (q, n) in product(options, repeat=2):
            if p * q and p * p == tracks[0] * m and q * q == tracks[1] * n:
                allowed.append((p, q))
        for wraps in product(allowed, repeat=len(sectors)):
            count += 1
            first = prod(wraps[0])
            label = tuple(first * prod(z) for z in wraps)
            if label not in selected:
                selected[label] = {
                    "tracks": list(tracks),
                    "copies": 0,
                    "wraps": {k: [1, v] for k, v in zip(sectors, label, strict=True)},
                }
            selected[label]["copies"] += 1
    return len(rules) ** 2 * 16 ** len(sectors), count, selected


def generate(spec):
    """Transfer the matching and matter tables, not the single-coordinate laws."""
    check(isinstance(spec, dict) and not {"opened", "select"} & spec.keys())
    model = parse(spec)
    rules = spec.get("rules", [-1, 0, 1])
    check(1 in rules and 2 in spec["sizes"] and len(spec["slopes"]) == 2)
    check(set(spec.get("required", ["volume", *model.sectors])) == {"volume", *model.sectors})
    a = spec["variation"]
    b = next(k for k in spec["slopes"] if k != a)
    second = parse(spec | {"variation": b})
    params = [v for v in spec.get("parameters", {}).values() if "bodies" in v]
    check(len(params) <= 1)
    shift = {}
    center = {}
    if params:
        x, y = map(number, params[0]["range"])
        for key, row in params[0]["bodies"].items():
            shift[key] = {k: str((y - x) * number(z) / 2) for k, z in row.items()}
            center[key] = {k: (x + y) * number(z) / 2 for k, z in row.items()}
    bodies = {
        key: {f: str(number(row.get(f, 0)) + center.get(key, {}).get(f, 0)) for f in (a, b)}
        for key, row in spec["bodies"].items()
    }
    total, count, profiles = assignments(model.sectors, rules)
    check(profiles)
    targets = {}
    catalogue = {}
    for signs, record in sorted(profiles.items()):
        tag = "mix" + "".join("P" if x > 0 else "N" for x in signs)
        u = [dot((0, *signs), z[-1]) for z in model.corners]
        v = [dot((0, *signs), z[-1]) for z in second.corners]
        check(min(u) > 0 or max(u) < 0, "Отклик опорного канала может обращаться в нуль")
        slopes = [Q(y) / x for x, y in zip(u, v, strict=True)]
        limits = min(slopes), max(slopes)
        targets[tag] = [{a: 1, b: str(k)} for k in limits]
        catalogue[tag] = record | {
            "clock": [str(min(u)), str(max(u))],
            "ratios": list(map(str, limits)),
        }
    src = spec["source"]
    table = {
        "fields": [b, a],
        "bodies": bodies,
        "shift": shift,
        "sources": src if isinstance(src, list) else [src],
        "pairs": spec["pairs"],
        "targets": targets,
    }
    return table, {
        "total": total,
        "surviving": count,
        "normalized": a,
        "other": b,
        "profiles": catalogue,
    }
