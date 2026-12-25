"""Exact projections of freely signed common-direction models, including zero gains."""

from fractions import Fraction as Q
from itertools import product

from .coherence_models import check
from .contrast import dot
from .latent_fit import strings
from .latent_lp import add_eq, linear, negate, optimum, vector
from .latent_models import axis
from .repair_fit import unpack
from .responses import _perspective


def group(records):
    return {
        s: [r for r in records.values() if r.source == s]
        for s in sorted({r.source for r in records.values()})
    }


def required(groups):
    return {
        s: rows
        for s, rows in groups.items()
        if any(not (r.band.lo <= 0 <= r.band.hi) for r in rows)
    }


def system(n, groups, signs):
    m, axes, cuts = _perspective(n, groups, signs)
    rows = [(tuple(map(Q, a)), Q(b)) for a, b in cuts]
    return m, {k: tuple(map(Q, v)) for k, v in axes.items()}, rows


def solve(rows, goal, proof, *, rays=False):
    sol = (optimum if rays else linear)(rows, goal)
    if proof:
        if "conflict" in sol:
            proof.exclusion(rows, sol["conflict"])
        else:
            proof.feasible(rows, vector(sol, "point"))
            if "ray" in sol:
                proof.feasible(
                    [(a, Q(0)) for a, b in rows] + [(negate(goal), Q(-1))], vector(sol, "ray")
                )
            else:
                proof.feasible([(negate(goal), -Q(sol["value"]))], vector(sol, "point"))
                w = unpack(sol["dual"], len(rows))
                proof.unique(
                    rows, goal, Q(sol["value"]), [w.get(i, Q(0)) for i in range(len(rows))]
                )
    return sol


def feasible(n, groups, proof=None):
    """Homogeneous feasibility. Rescale all nonzero inverse gains above one."""
    active = required(groups)
    log = []
    for tail in product((1, -1), repeat=max(0, len(active) - 1)):
        signs = dict(zip(active, (1, *tail))) if active else {}
        size, axes, rows = system(n, active, signs)
        rows.extend((negate(a), Q(-1)) for a in axes.values())
        sol = solve(rows, (Q(0),) * size, proof) if rows else {"point": ["0"] * n}
        log.append({"signs": signs, **sol})
        if "point" in sol:
            point = vector(sol, "point")
            direction = point[:n]
            gains = {s: signs[s] / dot(point, axes[s]) if s in signs else Q(0) for s in groups}
            for s, readings in groups.items():
                for r in readings:
                    y = gains[s] * dot(direction, map(Q, r.band.row))
                    check(r.band.lo <= y <= r.band.hi)
                    if proof:
                        proof.feasible([((Q(1),), Q(r.band.hi)), ((Q(-1),), -Q(r.band.lo))], (y,))
            return {
                "branches": log,
                "direction": strings(direction),
                "gains": {s: str(v) for s, v in gains.items()},
            }
    return {"branches": log}


def interior(rows, axes, proof):
    """Maximize the joint margin, capped at one, to decide strict positivity."""
    m = len(rows[0][0]) + 1
    augmented = [(a + (Q(0),), b) for a, b in rows]
    goal = axis(m, m - 1)
    augmented.append((goal, Q(1)))
    for a in axes.values():
        augmented.append((negate(a) + (Q(1),), Q(0)))
    sol = solve(augmented, goal, proof)
    return sol, "value" in sol and Q(sol["value"]) > 0


def branch(n, groups, signs, target, proof):
    m, axes, rows = system(n, groups, signs)
    add_eq(rows, axes[target.source], Q(1))
    rows.extend((negate(a), Q(0)) for a in axes.values())
    test, ok = interior(rows, axes, proof)
    record = {"signs": signs, "margin": test}
    if not ok:
        return record
    goal = tuple(map(Q, target.band.row)) + (Q(0),) * (m - n)
    return record | project(rows, axes, goal, proof)


def project(rows, axes, goal, proof):
    """Project a feasible branch, distinguishing open faces from attained limits."""
    bounds = []
    ends = []
    closed = []
    for side in (-1, 1):
        v = tuple(side * x for x in goal)
        sol = solve(rows, v, proof, rays=True)
        at = False
        if "ray" in sol:
            ends.append(None)
        else:
            val = Q(sol["value"])
            ends.append(side * val)
            at = all(dot(axis_, vector(sol, "point")) > 0 for axis_ in axes.values())
            if not at:
                face = list(rows)
                add_eq(face, v, val)
                sol["margin"], at = interior(face, axes, proof)
        closed.append(at)
        bounds.append(sol)
    return {"bounds": bounds, "interval": span(ends, closed)}


def span(ends, closed):
    return {"ends": [None if x is None else str(x) for x in ends], "closed": closed}


def union(items):
    parts = []
    for item in items:
        a, b = (None if x is None else Q(x) for x in item["ends"])
        left, right = item["closed"]
        parts.append((a, b, left, right))
    merged = []
    for a, b, left, right in sorted(parts, key=lambda u: (u[0] is not None, u[0], not u[2])):
        if merged:
            low, high, l, r = merged[-1]
            if high is None or a is None or high > a or (high == a and (r or left)):
                if high is not None and (b is None or b > high):
                    high, r = b, right
                elif high == b:
                    r = r or right
                merged[-1] = (low, high, l, r)
                continue
        merged.append((a, b, left, right))
    return [span([a, b], [l, r]) for a, b, l, r in merged]


def predict(n, groups, target, proof=None):
    """Called only after checking the common model on the observations."""
    active = required(groups)
    optional = target.source not in active
    others = sorted(active.keys() - {target.source})
    sources = [target.source, *others]
    rows = {s: groups.get(s, []) for s in sources}
    log = []
    parts = [span([0, 0], [True, True])] if optional else []
    for signs in product((1, -1), repeat=len(others)):
        rec = branch(n, rows, dict(zip(sources, (1, *signs), strict=True)), target, proof)
        log.append(rec)
        if "interval" in rec:
            parts.append(rec["interval"])
    check(parts)
    return {"can_switch_off": optional, "ranges": union(parts), "branches": log}
