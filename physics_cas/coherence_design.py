"""Minimax error without assuming a detectable reference source."""

from fractions import Fraction as Q

from .coherence_fit import solve
from .coherence_models import check
from .contrast import dot
from .latent_lp import negate, vector
from .repair_fit import unpack


def bound(target, local, proof):
    """All other gains may vanish. The symmetric error body gives matching
    indistinguishable worlds ±x and a linear estimator from the LP dual."""
    goal = tuple(map(Q, target.band.row))
    rows = []
    for r in local:
        a = tuple(map(Q, r.band.row))
        e = Q(r.band.hi - r.band.lo) / 2
        rows.extend(((a, e), (negate(a), e)))
    if not rows:
        rows = [((Q(0),) * len(goal), Q(0))]
    sol = solve(rows, goal, proof, rays=True)
    if "ray" in sol:
        v = vector(sol, "ray")
        check(dot(v, goal) >= 1 and all(dot(a, v) == 0 for a, _ in rows))
        return {"blind": sol["ray"]}
    w = unpack(sol["dual"], len(rows))
    weights = [w.get(2 * i, Q(0)) - w.get(2 * i + 1, Q(0)) for i in range(len(local))]
    value = Q(sol["value"])
    check(
        all(
            sum((a * Q(r.band.row[i]) for r, a in zip(local, weights, strict=True)), Q(0)) == t
            for i, t in enumerate(goal)
        )
    )
    check(sum((abs(x) * rows[2 * i][1] for i, x in enumerate(weights)), Q(0)) == value)
    check(dot(vector(sol, "point"), goal) == value)
    return {
        "radius": str(value),
        "extreme": sol["point"],
        "weights": {r.name: str(a) for r, a in zip(local, weights, strict=True) if a},
    }


def minimax(p, plans, proof):
    cache = {}
    certificates = []
    for plan in plans:
        indices = {}
        radii = []
        for k, t in p.targets.items():
            extra = tuple(name for name in plan["add"] if p.probes[name].source == t.source)
            key = k, extra
            if key not in cache:
                local = [r for r in p.observations.values() if r.source == t.source] + [
                    p.probes[name] for name in extra
                ]
                cache[key] = len(certificates)
                certificates.append(
                    {"target": k, "local": [r.name for r in local], **bound(t, local, proof)}
                )
            i = cache[key]
            indices[k] = i
            if "radius" in certificates[i]:
                check(k in plan["predict"])
                radii.append(Q(certificates[i]["radius"]) / p.scales[k])
        plan.update(guarantees=indices, finite=len(radii), worst=str(max(radii)) if radii else None)

    def score(plan):
        return -plan["finite"], Q(plan["worst"] or "0"), plan["cost"]

    best = min(map(score, plans))
    optimal = [i for i, r in enumerate(plans) if score(r) == best]
    return {"optimal": optimal, "selected": plans[optimal[0]], "certificates": certificates}
