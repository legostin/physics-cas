"""Evaluate a local scalar-tensor action and construct other actions on its orbit."""

import sympy as sp

from .coherence_models import number
from .exchange import action_slopes
from .orbit_algebra import flow
from .orbit_models import check


def coordinates(p, seed):
    check(
        isinstance(seed, dict)
        and {"action", "constants", "mass", "calibration", "steps"} == seed.keys()
    )
    raw = seed["calibration"]
    check(isinstance(raw, dict) and raw.keys() == p.drivers.keys())
    scales = [number(raw[k]) for k in p.drivers]
    check(all(abs(t) <= 1 for t in scales))
    channels = p.table.channels[: len(p.variables) - 1 - len(scales)]
    spec = {
        "action": seed["action"],
        "constants": seed["constants"],
        "masses": {"base": seed["mass"]},
    }
    j, d, u = action_slopes(spec, channels, ["base"])
    return j, sp.Matrix([*(10**6 * v for v in d), 10**6 * u["base"], *scales, 1])


def evaluate(p, j, v, proof):
    n = len(v) - 2 - len(p.drivers)
    at = dict(zip(p.variables, v[:-1], strict=True))

    def values(group, scale):
        return {k: str(scale * f.xreplace(at)) for k, f in group.items()}

    y = values(p.functions, 2 / j)
    violations = [
        k
        for k, r in p.table.observations.items()
        if not r.band.lo <= sp.Rational(y[k]) <= r.band.hi
    ]
    if proof:
        proof.point(p, j, at, y)

    def form(a):
        return f"1+({a})*phi/10^6"

    slopes = dict(zip(p.table.channels[:n], v[:n], strict=True))
    jet = {
        "action": {"kinetic": str(j), "gauge": form(-slopes.pop("alpha", 0))},
        "constants": {k: form(x) for k, x in slopes.items()},
        "mass": form(v[n]),
        "calibration": {k: str(at[sp.Symbol(k)]) for k in p.drivers},
    }
    return {
        "coordinates": list(map(str, v[:-1])),
        "first_order": jet,
        "source_numerators": values(p.sources, 1),
        "values": y,
        "outside_bands": violations,
    }


def synthesize(p, seed, basis, proof):
    j, base = coordinates(p, seed)
    origin = evaluate(p, j, base, proof)
    steps = seed["steps"]
    check(isinstance(steps, list) and 1 <= len(steps) <= 12)
    result = []
    for index, a in enumerate(basis):
        for raw in steps:
            t = number(raw)
            movement = flow(a, t)
            if movement is None:
                continue
            point = movement * base
            if any(abs(x) > 1 for x in point[len(point) - 1 - len(p.drivers) : -1]):
                continue
            w = evaluate(p, j, point, proof)
            check(all(w["values"][k] == origin["values"][k] for k in p.observations))
            changed = [k for k in p.functions if w["values"][k] != origin["values"][k]]
            result.append({"generator": index, "step": str(t), "changed": changed, **w})
    return {"metric": str(j), "base": origin, "alternatives": result}
