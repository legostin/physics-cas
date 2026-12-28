"""Uniform finite-time tests near reflected stationary points."""

from dataclasses import replace
from fractions import Fraction as Q

from . import evolve
from .evolve_bounds import certify, envelope, up
from .levels_models import number
from .mixing_cover import TAU_LO, check
from .mixing_wave import Wave
from .segment_family import difference, family, majorant, test_channels
from .segment_signal import minimum


def bound(model, c, parent, T, pad):
    a, b = [Wave.load(v) for v in parent["endpoints"]]
    # Keep identical reference data in every chart. Even an unstable
    # direction can be compared to the same oscillator on finite time.
    local = replace(model, matrix=c.matrix, signed=True)
    g = certify(model, majorant(a, b), T, pad, local=local)
    # The segment majorant is only an upper energy witness. Never exclude
    # the entire family because this sufficient bound failed.
    w = Wave.load(g["reference"])
    e = up(c.height.hi + Q(g["energy"]["range"][1]))
    e0, e1, d = (w0.energy(TAU_LO) for w0 in (a, b, difference(a, b)))
    value, t = minimum(e0, e1 - e0, -d)
    # For the lower bound, minimize the exact reference quadratic and
    # subtract the same uniform frequency and Taylor errors as before.
    low = c.height.lo + value - Q(g["energy"]["mismatch"]) - Q(g["energy"]["quartic"])
    low = max(Q(0), -up(-low))
    start = envelope(w, g["swap"], Q(g["reference"]["tangent"]), Q(0))
    A, B, C = model.matrix
    x, y = start
    line = up(c.height.hi + A.hi * x * x + 2 * B.absolute().hi * x * y + C.hi * y * y)
    path = max(line, c.path)
    return {
        "guard": g,
        "energy_upper": str(e),
        "energy_lower": str(low),
        "minimum_at": str(t),
        "base_minimum": str(value),
        "within": e <= model.budget.lo,
        "start": list(map(str, start)),
        "start_path": str(line),
        "path_upper": str(path),
        "connected": path <= model.budget.lo,
    }


def levels(f, table, tol):
    check(
        all(abs(r.t) + r.width <= f.horizon for r in table),
        "Укажите времена относительно опорного дня и проверьте горизонт",
    )
    check({r.side for r in table} == {-1, 1})
    out = []
    for w in f.waves[:2]:
        left = []
        right = []
        for i, r in enumerate(table):
            t = w.reference + r.t
            val = evolve.trace(w, t - r.width, t + r.width, tol, f.all_error)
            # z = reading + level, with the same level in all windows.
            if r.side == 1:
                right.append((val.lo - r.y, i))
            else:
                left.append((val.hi - r.y, i))
        a, i = max(left)
        b, j = min(right)
        out.append({"level": [str(a), str(b)], "active": [i, j]})
    lo = max(Q(s["level"][0]) for s in out)
    hi = min(Q(s["level"][1]) for s in out)
    return {"ends": out, "level": [str(lo), str(hi)], "passed": lo <= hi}


def model_view(parent, trial):
    return {k: parent[k] for k in ("potential", "endpoints", "horizon", "chord_error")} | {
        "guard": trial["guard"]
    }


def evaluate(parent, model, c, table, pad):
    T = Q(parent["horizon"])
    t = bound(model, c, parent, T, pad)
    src = parent["input"]["source"]
    tol = number(src.get("tolerance", "1/1000"))
    if Q(t["energy_lower"]) > model.budget.hi:
        return t | {"status": "over_budget"}
    if not t["within"] or t["guard"]["status"] != "bounded":
        return t | {"status": "unresolved"}
    r = model_view(parent, t)
    f = family(r)
    data = levels(f, table, tol)
    channels = test_channels(r, src.get("channels", {}), tol) if "channels" in src else {}
    ok = data["passed"] and all(v["passed"] for v in channels.values())
    return t | {"clock": data, "channels": channels, "status": "covered" if ok else "unresolved"}
