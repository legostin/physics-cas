"""Common responses with unknown positive gains, one gain per experimental group."""

from dataclasses import replace
from fractions import Fraction as Q

from .contrast import dot
from .index_fit import Envelope, solve, verify_witness


def coupled(rows, shape, weights, box):
    """For fixed weights the squared gains solve multiplicative difference constraints.

    At every left endpoint in group j, the unscaled lower envelope from
    group i must lie below the upper reading after both gains are applied.
    Starting from lower bounds, simple paths suffice unless a cycle grows.
    """
    points = [(dot(weights, r.left), dot(weights, r.right), r) for r in rows]
    envs = {g: Envelope(shape, [(h, r) for l, h, r in points if r.group == g]) for g in box}
    edges = {}
    for g, env in envs.items():
        for l, _, r in points:
            k = g, r.group
            ratio = env.at(l)[0] / r.hi**2
            if ratio > edges.get(k, 0):
                edges[k] = ratio
    gains = {g: l * l for g, (l, h) in box.items()}
    for _ in box:
        changed = False
        for (g, j), ratio in edges.items():
            if gains[j] < ratio * gains[g]:
                changed = True
                gains[j] = ratio * gains[g]
                if gains[j] > box[j][1] ** 2:
                    return None
        if not changed:
            break
    else:
        return None
    floor = min(gains[r.group] * r.lo**2 for r in rows) if shape == "monotone" else Q(0)
    knots = []
    for x in sorted({x for l, h, _ in points for x in (l, h)}):
        y = max(env.at(x)[0] * gains[g] for g, env in envs.items())
        knots.append((x, max(y, floor)))
    verify_witness(rows, shape, weights, {"joint": knots}, gains)
    return {
        "status": "witness",
        "gains_squared": {k: str(v) for k, v in gains.items()},
        "squared": {"joint": [[str(x), str(y)] for x, y in knots]},
    }


def relax(rows, box):
    # Original rows enforce gain cancellation within each group. Additional
    # rows allow independent endpoint gains, a necessary test across groups.
    return rows + tuple(
        replace(
            r, group="@all", name="@" + r.name, lo=box[r.group][0] * r.lo, hi=box[r.group][1] * r.hi
        )
        for r in rows
    )


def fit(p, support, shape, rows):
    if not p.calibration:
        return solve(p, support, shape, rows)

    def visit(box, depth):
        outer = solve(p, support, shape, relax(rows, box))
        if outer["status"] == "excluded":
            return outer
        weights = tuple(Q(outer["weights"][k]) for k in p.features)
        point = coupled(rows, shape, weights, box)
        if point:
            return point | {"weights": outer["weights"]}
        if not depth:
            return {"status": "unresolved"}
        k = max(box, key=lambda g: box[g][1] / box[g][0])
        a, b = box[k]
        mid = (a + b) / 2
        children = []
        for part in ((a, mid), (mid, b)):
            child = visit(box | {k: part}, depth - 1)
            if child["status"] == "witness":
                return child
            children.append(child)
        status = "excluded" if all(v["status"] == "excluded" for v in children) else "unresolved"
        return {"status": status, "split": k, "at": str(mid), "children": children}

    return visit(p.calibration, p.depth)
