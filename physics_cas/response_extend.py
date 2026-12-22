"""Can an exclusion survive removing every upper cutoff, even across poles?"""

from fractions import Fraction as Q
from itertools import combinations, product

from . import repair_fit as lp
from .cone import maximize
from .contrast import dot
from .drive_fit import old
from .drive_models import check
from .feedback_models import unit
from .resolve_models import affine


def faces(m, signals, targets, positive, signs):
    result = []
    for j in positive:
        result.append((tuple(-x for x in unit(len(m.params), j)), Q(0)))
    for (name, (l, h)), sign in zip(targets.items(), signs, strict=True):
        N, D = signals[name].top, signals[name].bottom
        # D here may have been sign-normalized inside the original box.
        # Branch on its sign afresh after removing the cutoffs.
        for expr in (-sign * D, sign * (N - h * D), sign * (l * D - N)):
            f = affine(expr, m.params)
            result.append((f.row, -f.offset))
    return result


def check_branch(rows, saved):
    n = len(rows[0][0])
    if saved is None:
        cols = list(zip(*(row for row, _ in rows), strict=True))
        cols.extend([tuple(-v for v in c) for c in cols])
        sol = maximize(cols, [b for _, b in rows], [Q(0)] * (2 * n))
        if sol.feasible:
            point = [sol.x[i] - sol.x[n + i] for i in range(n)]
            saved = {"point": list(map(str, point))}
        else:
            saved = {"dual": lp.pack(dict(enumerate(sol.prices)))}
    if "point" in saved:
        x = list(map(Q, saved["point"]))
        check(len(x) == n and all(dot(a, x) <= b for a, b in rows))
        return {"point": list(map(str, x))}
    W = lp.unpack(saved["dual"], len(rows))
    check(all(v >= 0 for v in W.values()))
    check(all(sum(v * rows[j][0][i] for j, v in W.items()) == 0 for i in range(n)))
    check(sum(v * rows[j][1] for j, v in W.items()) < 0)
    return {"dual": lp.pack(W)}


def extension(m, signals, targets, saved):
    """A feasible closed branch may include 0/0. Use it only to withhold exclusion."""
    if not 1 <= len(targets) <= 6:
        return {"status": "skipped"}
    eligible = [j for j, (a, _) in enumerate(m.bounds) if a >= 0]
    trials = []
    for size in range(len(eligible) + 1):
        for positive in combinations(eligible, size):
            branches = []
            for signs in product((-1, 1), repeat=len(targets)):
                rows = faces(m, signals, targets, positive, signs)
                result = check_branch(
                    rows, old(saved, "trials", len(trials), "branches", len(branches))
                )
                branches.append(result | {"signs": list(signs)})
                if "point" in result:
                    break
            trials.append({"nonnegative": list(positive), "branches": branches})
            if "dual" in branches[-1]:
                return {
                    "status": "excluded",
                    "trials": trials,
                    "nonnegative": [str(m.params[j]) for j in positive],
                }
    return {"status": "unresolved", "trials": trials}


def targets_for(A, B, keys):
    targets = {}
    for key in keys:
        a, b = A[key], B[key]
        center = Q(a.top / a.bottom)
        width = a.width + b.error
        targets[key] = (center - width, center + width)
    return targets


def extend(p, samples, plan, saved):
    info = {}
    for name in plan["separated"]:
        a, b = name.split("|")
        if p.models[a].params:
            a, b = b, a
        if p.models[a].params or not p.models[b].params:
            continue
        targets = targets_for(samples[a], samples[b], plan["selected"])
        rec = extension(p.models[b], samples[b], targets, old(saved, name))
        info[name] = rec | {
            "candidate": b,
            "reference": a,
            "targets": {k: list(map(str, r)) for k, r in targets.items()},
        }
    return info
