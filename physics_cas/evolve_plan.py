"""Maximin three-date contrast for families of nonlinear signal forecasts."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor

from .beat_plan import open_plan
from .evolve_model import root
from .levels_models import number
from .mixing_cover import TAU_HI, check
from .mixing_wave import Wave, field, norm2
from .relay import named

GRID = 10**10


def forecasts(result, start, count, half):
    """A nonnegative exposure has the given centroid and radius ≤ half."""
    check(result["status"] == "bounded")
    start, half = Q(start), Q(half)
    check(half >= 0 and type(count) is int and count > 0)
    run = result["orbit"]
    wave = replace(Wave.load(run["reference"]), offset=Q(0), drift=Q(0))
    T = number(result["input"]["horizon"])
    error = Q(run["total_error"])
    check(wave.reference - T <= start - half and start + count - 1 + half <= wave.reference + T)
    a, b = TAU_HI / wave.slow, TAU_HI / wave.fast
    A, B = root(norm2(wave.p)).hi, root(norm2(wave.q)).hi
    bound = abs(wave.m) * wave.energy(TAU_HI) + 2 * abs(wave.n) * a * b * A * B
    table = []
    for k in range(count):
        t = start + k
        s, e = field(wave.p, (t - wave.reference) / wave.slow)
        x = min(A, abs(s) + e + half * a * A)
        cap = bound + abs(wave.n) * (a * a + b * b) * x * B
        r = wave.point(t).expand(error + cap * half**2 / 2)
        table.append((floor(r.low * GRID), ceil(r.high * GRID)))
    return table


def contrast(signal, i, h):
    a, b = signal[i - h]
    x, y = signal[i]
    c, d = signal[i + h]
    return (2 * x - b - d, 2 * y - a - c)


def schedule(data, trials):
    check(isinstance(data, dict) and data.keys() == {"first", "days", "step", "radius", "families"})
    start, half = map(number, (data["first"], data["radius"]))
    count, cap = data["days"], data["step"]
    check(
        type(count) is int
        and type(cap) is int
        and 3 <= count <= 730
        and 1 <= cap <= 180
        and 0 <= half <= Q(1, 2)
    )
    names = named(data["families"], 8)
    check("affine" not in names)
    members = data["families"]
    seen = []
    for name in names:
        group = members[name]
        check(
            isinstance(group, list)
            and group
            and all(isinstance(k, str) and k in trials for k in group)
        )
        seen.extend(group)
    check(len(seen) == len(trials) == len(set(seen)))
    table = {k: forecasts(v, start, count, half) for k, v in trials.items()}
    best = None
    size = 0
    for h in range(1, min(cap, (count - 1) // 2) + 1):
        for i in range(h, count - h):
            spans = {k: contrast(v, i, h) for k, v in table.items()}
            gates = [(0, 0)]
            for name in names:
                group = members[name]
                gates.append((min(spans[k][0] for k in group), max(spans[k][1] for k in group)))
            gap = min(max(a - d, c - b) for (a, b), (c, d) in combinations(gates, 2))
            if best is None or (gap, -i, -h) > best[:3]:
                best = (gap, -i, -h, gates, spans)
            size += 1
    gap, i, h, gates, spans = best

    def values(row):
        return [str(Q(x, 2 * GRID)) for x in row]

    return {
        "families": ["affine", *names],
        "times": list(map(str, (start - i + h, start - i, start - i - h))),
        "spacing": -h,
        "candidates": size,
        "intervals": [values(row) for row in gates],
        "individual": {k: values(v) for k, v in spans.items()},
        "gap": str(Q(max(0, gap), 2 * GRID)),
        "halfwidth_limit": str(Q(max(0, gap), 8 * GRID)),
        "status": "separated" if gap > 0 else "overlap",
    }


def research(spec, study, fmt):
    check({"models", "calendar"} <= spec.keys() <= {"models", "calendar", "readings"})
    models = spec["models"]
    results = {}
    for k in named(models, 16):
        check(isinstance(models[k], dict) and not {"models", "channels"} & models[k].keys())
        results[k] = study(models[k])
    plan = schedule(spec["calendar"], results)
    z = {"format": fmt, "input": spec, "plan": plan, "status": plan["status"]}
    if "readings" in spec:
        opening = open_plan(plan, spec["readings"])
        labels = [plan["families"][i] for i in opening["accepted"]]
        z.update(opening=opening, consistent=labels, status="compatible" if labels else "refuted")
    return z
