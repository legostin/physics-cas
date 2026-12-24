"""Certifying unions of sparse models with bounded errors and arbitrary group failures."""

from fractions import Fraction as Q

import sympy as sp

from . import repair_fit as lp
from .cone import Unbounded
from .contrast import dot
from .resilient_models import TRUST, Band, check


def constraints(p, supports, dropped, plan):
    """A common future output exists iff every pair of reliable bands intersects."""
    n = sum(map(len, supports))
    start = 0
    for side, ids in enumerate(supports):
        for item in p.data:
            g, r = item.group, item.band
            if g not in dropped[side]:
                row = (Q(0),) * start + lp.restrict(r.row, ids) + (Q(0),) * (n - start - len(ids))
                yield ((side, g),), Band(r.name, row, r.fixed, r.y, r.width)
        start += len(ids)
    for idx in plan:
        item = p.menu[idx]
        g, r = item.group, item.band
        if all(g not in mask for mask in dropped):
            row = lp.restrict(r.row, supports[0]) + tuple(-r.row[j] for j in supports[1])
            yield ((0, g), (1, g)), Band(r.name, row, Q(0), Q(0), 2 * r.width)


def objective(p, supports):
    return tuple(
        (1 if side == 0 else -1) * p.target[j] for side, ids in enumerate(supports) for j in ids
    )


def analyze(rows, goal, bounding, saved):
    ids = tuple(range(len(goal)))
    if saved is not None:
        fit = saved["fit"]
    elif rows:
        fit = lp.fit(rows, ids)
    else:
        fit = {"scale": "0", "point": ["0"] * len(goal), "dual": {}}
    lp.validate_fit(rows, ids, fit)
    result = {"fit": fit}
    if "conflict" in fit:
        return result, set(map(int, fit["conflict"]))
    if not bounding:
        return result, set()
    if saved is not None:
        bounds = saved.get("bounds")
    else:
        try:
            if not rows and any(goal):
                raise Unbounded
            bounds = lp.bounds(rows, ids, goal)
        except Unbounded:
            bounds = None
    if bounds is None:
        if saved is None:
            M = sp.Matrix([r.row for r in rows]) if rows else sp.zeros(0, len(goal))
            ray = next(tuple(map(Q, v)) for v in M.nullspace() if dot(v, goal))
        else:
            ray = tuple(map(Q, saved["ray"]))
        check(len(ray) == len(goal) and dot(ray, goal) and all(not dot(r.row, ray) for r in rows))
        return result | {"ray": list(map(str, ray))}, set()
    lp.validate_bounds(rows, ids, goal, bounds)
    active = {int(j) for edge in bounds if edge for j in edge["dual"]}
    return result | {"bounds": bounds, "range": list(map(str, lp.endpoints(bounds)))}, active


def cover(p, supports, plan=(), saved=None, *, precision=False):
    """Branch only on groups used by a conflict or a certified endpoint."""
    todo = [tuple(frozenset() for _ in supports)]
    seen = set()
    goal = objective(p, supports)
    while todo:
        dropped = todo.pop()
        if dropped in seen:
            continue
        seen.add(dropped)
        check(len(seen) <= 20000, "Исчерпан бюджет проверки отказов")
        pairs = list(constraints(p, supports, dropped, plan))
        rows = [r for _, r in pairs]
        item = saved[len(seen) - 1] if saved is not None else None
        if precision:
            from .resilient_precision import threshold

            cert, active = threshold(pairs, len(goal), item)
        else:
            cert, active = analyze(rows, goal, len(supports) == 1 or p.tolerance is not None, item)
        yield {"ignored": [sorted(mask) for mask in dropped], **cert}
        branches = {x for j in active for x in pairs[j][0]}
        for side, g in sorted(branches, reverse=True):
            if g != TRUST and len(dropped[side]) < p.faults:
                masks = list(dropped)
                masks[side] = masks[side] | {g}
                todo.append(tuple(masks))


def merge(intervals):
    if None in intervals:
        return None
    parts = []
    for a, b in sorted(tuple(map(Q, v)) for v in intervals):
        if not parts or parts[-1][1] < a:
            parts.append([a, b])
        else:
            parts[-1][1] = max(b, parts[-1][1])
    return [list(map(str, v)) for v in parts]


def survey(p, saved=None):
    trials = []
    frontier = []
    intervals = []
    for ids in p.supports():
        nodes = list(
            cover(p, (ids,), saved=saved[len(trials)]["nodes"] if saved is not None else None)
        )
        item = {"ids": list(ids), "nodes": nodes}
        feasible = [i for i, node in enumerate(nodes) if "conflict" not in node["fit"]]
        if feasible:
            level = min(len(nodes[i]["ignored"][0]) for i in feasible)
            item.update(
                min_faults=level,
                example=next(i for i in feasible if len(nodes[i]["ignored"][0]) == level),
            )
            if not any(
                set(trials[i]["ids"]) <= set(ids) and trials[i]["min_faults"] <= level
                for i in frontier
            ):
                frontier.append(len(trials))
            if len(ids) == p.terms + len(p.always):
                ranges = [nodes[i].get("range") for i in feasible]
                item["ranges"] = merge(ranges)
                intervals.extend(ranges)
        trials.append(item)
    return {"trials": trials, "minimal": frontier, "ranges": merge(intervals)}


def models(p, report):
    return [
        tuple(item["ids"])
        for item in report["trials"]
        if "min_faults" in item and len(item["ids"]) == p.terms + len(p.always)
    ]
