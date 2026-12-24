"""Sharp conditional minimax error of fixed probe sets for an arbitrary estimator."""

from fractions import Fraction as Q
from itertools import product

import sympy as sp

from .calibrate_fit import cones, decode
from .calibrate_models import check
from .coherence_fit import solve
from .contrast import dot
from .latent_fit import strings
from .latent_lp import negate, vector


def invisible(p, plan):
    # An unconstrained change in the original coefficients remains invisible
    # with the lifted calibration terms held constant far enough along the ray.
    a = [p.rows[k][: p.n] for k in (*p.observed, *plan)] + [v[: p.n] for v, _ in p.fixed]
    return [tuple(map(Q, x)) for x in (sp.Matrix(a) if a else sp.zeros(0, p.n)).nullspace()]


def escape(p, plan, target, point, direction, proof):
    goal = p.rows[target]
    scale = dot(goal[: p.n], direction)
    ray = tuple(x / scale for x in direction) + (Q(0),) * len(p.drivers)
    distance = Q(0)
    for i, d in enumerate(p.drivers.values()):
        slope = dot(d, ray[: p.n])
        if slope:
            distance = max(distance, (abs(point[p.n + i]) + abs(dot(d, point[: p.n]))) / abs(slope))
    start = tuple(v + distance * w for v, w in zip(point, ray, strict=True))
    for idx, (_, rows) in enumerate(cones(p)):
        if all(dot(a, start) <= b and dot(a, ray) <= 0 for a, b in rows):
            homogeneous = [(a, Q(0)) for a, _ in rows]
            for k in plan:
                homogeneous.extend(((p.rows[k], Q(0)), (negate(p.rows[k]), Q(0))))
                check(dot(p.rows[k], ray) == 0)
            check(dot(goal, ray) == 1)
            homogeneous.append((negate(goal), Q(-1)))
            if proof:
                proof.feasible(rows, start)
                proof.feasible(homogeneous, ray)
            return {"cell": idx, "start": strings(start), "ray": strings(ray)}
    raise ArithmeticError("Потеряно невидимое направление")


def joint(p, plan, left, right):
    padding = (Q(0),) * p.size
    rows = [(a + padding, b) for a, b in left] + [(padding + a, b) for a, b in right]
    for k in plan:
        a = p.rows[k]
        width = Q(2 * p.table.probes[k].band.hi)
        r = a + negate(a)
        rows.extend(((r, width), (negate(r), width)))
    return rows


def ambiguity(p, plan, target, point):
    a, b = point[: p.size], point[p.size :]
    y = {}
    for k in plan:
        u, w = dot(p.rows[k], a), dot(p.rows[k], b)
        check(abs(u - w) <= 2 * Q(p.table.probes[k].band.hi))
        y[k] = str((u + w) / 2)
    return {
        "first": decode(p, a),
        "second": decode(p, b),
        "centers": y,
        "values": strings((dot(p.rows[target], a), dot(p.rows[target], b))),
    }


def worst(p, cells, plan, target, nullspace, proof):
    row = p.rows[target]
    v = next((v for v in nullspace if dot(row[: p.n], v)), None)
    if v:
        return {"escape": escape(p, plan, target, cells[0][2], v, proof)}
    goal = row + negate(row)
    log = []
    best = None
    for (i, left, _), (j, right, _) in product(cells, repeat=2):
        sol = solve(joint(p, plan, left, right), goal, proof, rays=True)
        log.append({"cells": [i, j], **sol})
        if "ray" in sol:
            return {"branches": log}
        if "value" in sol and (best is None or Q(sol["value"]) > best):
            best = Q(sol["value"])
            witness = len(log) - 1
    check(best is not None and best >= 0)
    example = ambiguity(p, plan, target, vector(log[witness], "point"))
    return {"radius": str(best / 2), "branches": log, "witness": witness, "example": example}


def search(p, cells, proof):
    check(
        len(cells) ** 2 * len(p.plans) * len(p.table.targets) <= 8192,
        "Слишком много совместных задач. Уменьшите бюджет или число направлений ошибок",
    )
    out = []
    for plan in p.plans:
        nullspace = invisible(p, plan)
        targets = {k: worst(p, cells, plan, k, nullspace, proof) for k in p.table.targets}
        radii = [Q(v["radius"]) / p.table.scales[k] for k, v in targets.items() if "radius" in v]
        out.append(
            {
                "add": list(plan),
                "cost": sum(p.table.costs[k] for k in plan),
                "targets": targets,
                "finite": len(radii),
                "worst": str(max(radii)) if radii else None,
            }
        )

    def score(item):
        return -item["finite"], Q(item["worst"] or "0"), item["cost"]

    best = min(map(score, out))
    optimal = [i for i, item in enumerate(out) if score(item) == best]
    return {
        "plans": out,
        "optimal": optimal,
        "selected": {k: v for k, v in out[optimal[0]].items() if k != "targets"},
    }
