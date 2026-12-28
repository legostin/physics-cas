"""Independent interval validation for a proposed counterexample."""

from dataclasses import replace
from fractions import Fraction as Q

from .hierarchy_fit import compile_rows
from .levels_models import number
from .mixing_bounds import limits, rows
from .mixing_cover import TAU_HI, TAU_LO, Row, check
from .mixing_wave import Wave
from .predict_cover import receiver
from .relay_fit import trace


def windows(spec):
    """Work in the original time and measurement coordinates, before centering."""
    data = spec["source"]["data"]
    if "observations" in data:
        src = []
        for t, l, h, a, b, g, _ in compile_rows(data["observations"]):
            src.extend((Row(t, (h - l) / 2, a, 1, g), Row(t, (h - l) / 2, b, -1, g)))
    else:
        src = rows(data)
    query = spec["target"]
    mode = query.get("sampling", "some")
    if mode != "some":
        query = query | {"sampling": "some"}
    return (src, spec["sampling"]), (receiver(query, Q(0)), mode)


def levels(table, mode, wave, tol):
    # A signed observation supplies one half-line for the shared offset.
    # The two sides of an interval share a time by continuity.
    def test(at):
        l, i = max((y, k) for k, (s, y) in enumerate(at) if s == 1)
        h, j = min((y, k) for k, (s, y) in enumerate(at) if s == -1)
        return {"range": [str(l), str(h)], "active": [i, j], "margin": str((h - l) / 2)}

    inner = []
    outer = []
    for row in table:
        radius = row.width if mode != "center" else Q(0)
        z = trace(wave, row.t - radius, row.t + radius, tol)
        if row.side == 1:
            a, b = (z.lo, z.a) if mode == "all" else (z.b, z.hi)
        else:
            a, b = (z.hi, z.b) if mode == "all" else (z.a, z.lo)
        inner.append((row.side, row.y - a))
        outer.append((row.side, row.y - b))
    a, b = test(inner), test(outer)
    check(Q(a["margin"]) <= Q(b["margin"]))
    result = {"inner": a, "outer": b, "sampling": mode, "constraints": len(table)}
    if Q(a["margin"]) >= 0:
        result["level"] = str(sum(map(Q, a["range"])) / 2)
    return result


def witness(spec, p):
    x = spec["witness"]
    check(isinstance(x, dict) and {"shape"} <= x.keys() <= {"shape", "tolerance"})
    check(isinstance(x["shape"], dict) and "offset" not in x["shape"])
    w = Wave.load(x["shape"] | {"offset": 0})
    tol = number(x.get("tolerance", "1/1000"))
    check(0 < tol <= 1)
    t, _ = limits(spec["source"]["law"])
    low, high = w.energy(TAU_LO), w.energy(TAU_HI)
    (source, a), (target, b) = windows(spec)
    src = levels(source, a, w, tol)
    dst = levels(target, b, replace(w, drift=Q(0)), tol)
    ok = w.slow <= t and high <= p.energy and "level" in src and "level" in dst
    return {
        "status": "counterexample" if ok else "unconfirmed",
        "energy": [str(low), str(high)],
        "source": src,
        "target": dst,
        "jump_used": "0",
    }
