"""Eliminate unknown launch states and compare observable behavior for every time."""

from fractions import Fraction as Q

import sympy as sp

from . import repair_fit as lp
from .contrast import dot
from .feedback_graphs import fit, projection
from .feedback_models import unit
from .feedback_time import combine
from .passive_models import check
from .repair_models import Band


def row_next(row, matrix):
    return tuple(dot(row, col) for col in zip(*matrix, strict=True))


def response(model, c, t):
    # k=0 is the earliest retarded tick. Later-arriving sensors have
    # smaller advances. A common distance is absorbed in the unknown state.
    delay, row = model.sensors[c]
    k = t + max(d for d, _ in model.sensors.values()) - delay
    norm = max(sum(map(abs, line)) for line in model.transition)
    # Backward propagation of a row. If |ΔM|_∞ <= beta at every step,
    # the l1 discrepancy grows by (norm+beta) e + beta ||row||_1.
    err = model.calibration
    for _ in range(k):
        err = (norm + model.propagation) * err + model.propagation * sum(map(abs, row))
        row = row_next(row, model.transition)
    return row, err * model.limit


def coupling(p, left, right):
    # Find a single map T of unknown launch states. Equality of observable
    # sequences for n1+n2 steps propagates by Cayley-Hamilton on the direct sum.
    n = len(left.ids) + len(right.ids)
    a, b = [], []
    for c in p.channels:
        for t in range(n):
            a.append(response(left, c, t)[0])
            b.append(response(right, c, t)[0])
    rows = list(zip(*b, strict=True))
    cols = []
    for col in zip(*a, strict=True):
        v = combine(rows, col)
        if v is None:
            return None
        cols.append(v)
    mat = tuple(zip(*cols, strict=True))
    check(all(row_next(x, mat) == y for x, y in zip(b, a, strict=True)))
    norm = max(sum(map(abs, row)) for row in mat)
    return {
        "source": left.name,
        "target": right.name,
        "ticks": n,
        "map": [list(map(str, row)) for row in mat],
        "covers_box": norm * left.limit <= right.limit,
    }


def data(p, model, revealed):
    rows = []
    readings = p.data + [(c, t, y) for _, c, t, y in revealed if y is not None]
    for c, t, y in readings:
        v, e = response(model, c, t)
        rows.append(Band(f"{c}.{t}", v, Q(0), y, p.error + e))
    for i in model.ids:
        rows.append(Band(f"initial{i}", unit(len(model.ids), i), Q(0), Q(0), model.limit))
    return tuple(rows)


def old(saved, *keys):
    if saved is None:
        return None
    for key in keys:
        saved = saved[key]
    check(isinstance(saved, dict))
    return saved


def stage(p, m, opened, saved):
    rows = data(p, m, opened)
    info = fit(rows, m.ids, saved)
    if "conflict" in info:
        return {"status": "excluded", "fit": info}
    result = {"status": "compatible", "fit": info}
    if m.propagation or m.calibration:
        exact = tuple(
            Band(r.name, r.row, Q(0), r.y, p.error) if i < len(rows) - len(m.ids) else r
            for i, r in enumerate(rows)
        )
        result["nominal"] = {"fit": fit(exact, m.ids, old(saved, "nominal"))}
        if "conflict" in result["nominal"]["fit"]:
            result["status"] = "unresolved"
    return result


def model_fit(p, m, saved):
    training = stage(p, m, [], old(saved, "training"))
    result = {"training": training}
    if training["status"] == "excluded":
        return result
    rows = data(p, m, [])
    rank = sp.Matrix([r.row for r in rows[: -len(m.ids)]]).rank()
    result.update(rank=int(rank), predictions={})
    for label, c, t, y in p.tests:
        row, e = response(m, c, t)
        val = projection(rows, m.ids, row, old(saved, "predictions", label))
        lo, hi = lp.endpoints(val["proof"])
        val.update(padding=str(e), range=[str(lo - e), str(hi + e)])
        if y is not None:
            val["overlap"] = lo - e - p.error <= y <= hi + e + p.error
        result["predictions"][label] = val
    if any(y is not None for _, _, _, y in p.tests):
        result["joint"] = stage(p, m, p.tests, old(saved, "joint"))
    return result
