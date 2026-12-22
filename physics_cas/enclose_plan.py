"""Choose a two-tick test against entire outer families, including uncertain gain."""

from fractions import Fraction as Q
from itertools import combinations

from .bridge_models import num
from .drive_models import check
from .enclose_family import Band
from .expressions import symbols
from .passive_models import vector


def contrast(direction, lo, hi, weight, gain, slew, strength):
    # z = d^T y1 - t d^T y0 - weight * monitor.
    # For ||d||_2=1 and q=d^T A d, z/u0=q-t+(1-weight*g)*u1/u0.
    pivot = (lo.hi + hi.lo) / 2
    loss = slew * max(abs(1 - weight * g) for g in (gain.lo, gain.hi))
    amp = (1 + abs(pivot)) * sum(map(abs, direction)) + weight
    margin = (hi.lo - lo.hi) / 2 - loss
    threshold = max(Q(0), strength * margin / amp)
    return {
        "pivot": str(pivot),
        "weight": str(weight),
        "loss": str(loss),
        "amplifier": str(amp),
        "margin": str(margin),
        "threshold": str(threshold),
    }


def bounds(block, d):
    u, v = d
    a, b, c = [Band.parse(block["ranges"][n]) for n in ("A11", "A22", "A12")]
    return [a.scale(u) + c.scale(v), b.scale(v) + c.scale(u)]


def setup(raw):
    check(isinstance(raw, dict) and set(raw) == {"gain", "slew", "strength", "error", "directions"})
    g = Band(*vector(raw["gain"], 2))
    slew, strength, error = [num(raw[k]) for k in ("slew", "strength", "error")]
    check(0 < g.lo <= g.hi and min(slew, strength, error) >= 0)
    devices = raw["directions"]
    check(
        isinstance(devices, list)
        and 0 < len(devices) <= 64
        and all(isinstance(r, list) and len(r) == 2 for r in devices)
    )
    symbols([name for name, _ in devices])
    dirs = {k: vector(v, 2) for k, v in devices}
    check(
        all(u * u + v * v == 1 for u, v in dirs.values()),
        "Направления должны иметь единичную длину",
    )
    return dirs, g, slew, strength, error


def plan(raw, classes):
    dirs, g, slew, strength, error = setup(raw)
    families = classes["families"]
    if len(families) != 2 or classes["visible"]["status"] != "excluded":
        return {"status": "need_two_families"}
    trials = []
    for name, d in dirs.items():
        intervals = {}
        for family in families:
            v = bounds(family, d)
            intervals[family["name"]] = v[0].scale(d[0]) + v[1].scale(d[1])
        left, right = sorted(intervals, key=lambda k: intervals[k].mid)
        for w in (Q(0), 1 / g.mid):
            proof = contrast(d, intervals[left], intervals[right], w, g, slew, strength)
            trials.append(
                {
                    "device": name,
                    "low": left,
                    "high": right,
                    "responses": {k: v.show() for k, v in intervals.items()},
                    **proof,
                }
            )
    i = max(range(len(trials)), key=lambda j: Q(trials[j]["threshold"]))
    trial = trials[i]
    return {
        "status": "guaranteed" if Q(trial["threshold"]) > error else "unresolved",
        "selected": trial["device"],
        "index": i,
        "threshold": trial["threshold"],
        "trials": trials,
    }


def acceptable(d, gain, slew, strength, error, raw, ad):
    # Two unknown pulse samples. Intersect all half planes a*u0+b*u1<=c.
    # The set is bounded by the first reading and the bound on |u1/u0|.
    y0, y1 = vector(raw["first"], 2), vector(raw["second"], 2)
    planes = [(-1, 0, -strength), (-slew, 1, 0), (-slew, -1, 0)]
    for x, l, r, c in zip(d, y0, y1, ad, strict=True):
        planes.extend(
            [(x, 0, l + error), (-x, 0, -l + error), (c.lo, x, r + error), (-c.hi, -x, -r + error)]
        )
    if "monitor" in raw:
        y = num(raw["monitor"])
        interval = Band(y - error, y + error) * Band(1 / gain.hi, 1 / gain.lo)
        planes.extend([(0, 1, interval.hi), (0, -1, -interval.lo)])
    for (a, b, c), (p, q, r) in combinations(planes, 2):
        det = Q(a * q - b * p)
        if det:
            x = (c * q - b * r) / det
            y = (a * r - c * p) / det
            if all(k * x + l * y <= h for k, l, h in planes):
                return [str(x), str(y)]
    return None


def open_test(config, classes, design, raw):
    check(design["status"] in ("guaranteed", "unresolved"))
    dirs, g, slew, strength, error = setup(config)
    trial = design["trials"][design["index"]]
    check(
        isinstance(raw, dict)
        and {"device", "first", "second"} <= set(raw) <= {"device", "first", "second", "monitor"}
    )
    check(raw["device"] == trial["device"], "Ожидалось выбранное направление")
    d = dirs[trial["device"]]
    weight = Q(trial["weight"])
    t = Q(trial["pivot"])
    readings = {}
    for f in classes["families"]:
        relaxed = acceptable(d, g, slew, strength, error, raw, bounds(f, d))
        pulse = None
        if f["witness"]:
            m = f["witness"]["model"]["stiffness"]
            ad = [sum(d[j] * Q(v[j]) for j in range(2)) for v in m[:2]]
            pulse = acceptable(d, g, slew, strength, error, raw, [Band(v, v) for v in ad])
            check(not pulse or relaxed)
        readings[f["name"]] = {
            "status": "excluded" if not relaxed else "witness" if pulse else "unresolved",
            "outer_pulse": relaxed,
            "witness_pulse": pulse,
        }
    value = None
    if not weight or "monitor" in raw:
        value = str(
            sum(
                v * (num(y) - t * num(x))
                for v, x, y in zip(d, raw["first"], raw["second"], strict=True)
            )
            - weight * num(raw.get("monitor", "0"))
        )
    if design["status"] == "guaranteed" and value is not None:
        for name, sign in ((trial["low"], -1), (trial["high"], 1)):
            check(readings[name]["status"] == "excluded" or Q(value) * sign > 0)
    return {"contrast": value, "results": readings}
