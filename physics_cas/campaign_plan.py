"""Minimax batch design over correlated, possibly disconnected prediction sets."""

from fractions import Fraction as Q
from itertools import combinations, product

from .campaign_models import check
from .contrast import dot
from .latent_fit import strings
from .latent_lp import linear, negate, vector
from .latent_models import axis
from .repair_fit import unpack


def contrast(probes, batch, parts, prices, t, proof):
    """Read off a maximally robust scalar observable from the price of agreement."""
    a, b = parts
    j = len(a.rows) + len(b.rows) + 1
    w = [prices.get(j + 2 * i, Q(0)) - prices.get(j + 2 * i + 1, Q(0)) for i in range(len(batch))]
    scale = max(map(abs, w))
    check(scale > 0)
    w = tuple(x / scale for x in w)
    width = sum(abs(c) * probes[k].error for c, k in zip(w, batch, strict=True))
    limits = []
    start = 0
    for s, part in zip((-1, 1), parts, strict=True):
        weights = [prices.get(start + i, Q(0)) / scale for i in range(len(part.rows))]
        target = tuple(
            s * dot(w, col) for col in zip(*(part.signals[k] for k in batch), strict=True)
        )
        bound = dot(weights, [rhs for _, rhs in part.rows])
        check(
            all(
                dot(weights, col) == v
                for col, v in zip(zip(*(r for r, _ in part.rows), strict=True), target, strict=True)
            )
        )
        if proof:
            proof.unique(part.rows, target, bound, weights)
        limits.append(s * bound)
        start += len(part.rows)
    left, right = limits
    check(left - right == 2 * width * t)
    if proof:
        proof.gap(left, right, width, t)
    return {
        "weights": dict(zip(batch, strings(w), strict=True)),
        "first_min": str(left),
        "second_max": str(right),
        "error": str(width),
        "threshold": str((left + right) / 2),
    }


def agreement(probes, batch, parts, proof=None):
    """First scale at which all the indicated pieces can produce the same readings."""
    dims = [len(item.point) for item in parts]
    n = 1 + sum(dims)
    zero = (Q(0),) * n
    rows = []
    start = 0
    for piece, d in zip(parts, dims, strict=True):
        for row, b in piece.rows:
            rows.append((zero[:start] + row + zero[start + d :], b))
        start += d
    goal = negate(axis(n, n - 1))
    rows.append((goal, Q(0)))
    for key in batch:
        for i, j in combinations(range(len(parts)), 2):
            # Closed intervals on the line meet iff every pair meets.
            v = tuple(
                x
                for k, part in enumerate(parts)
                for x in (
                    part.signals[key]
                    if k == i
                    else negate(part.signals[key])
                    if k == j
                    else zero[: dims[k]]
                )
            )
            for w in (v, negate(v)):
                rows.append((w + (-2 * probes[key].error,), Q(0)))
    sol = linear(rows, goal)
    point = vector(sol, "point")
    t = point[-1]
    check(t >= 0 and t == -Q(sol["value"]))
    chunks = []
    start = 0
    for d in dims:
        chunks.append(point[start : start + d])
        start += d
    common = {}
    for k in batch:
        signals = [dot(part.signals[k], x) for part, x in zip(parts, chunks, strict=True)]
        y = (max(signals) + min(signals)) / 2
        check(all(abs(a - y) <= probes[k].error * t for a in signals))
        common[k] = str(y)
    if proof:
        proof.feasible(rows, point)
    out = {
        "scale": str(t),
        "common": common,
        "points": list(map(strings, chunks)),
        "dual": sol["dual"],
    }
    prices = unpack(sol["dual"], len(rows))
    if t and len(parts) == 2:
        out["contrast"] = contrast(probes, batch, parts, prices, t, proof)
    elif proof and t:
        proof.unique(rows, goal, -t, [prices.get(i, Q(0)) for i in range(len(rows))])
    return out


def choose(p, models, proof=None):
    if len(models) < 2:
        return [], None
    available = sorted(p.probes.keys() - p.observed.keys())
    plans = []
    count = 0

    def evaluate(batch, cost):
        nonlocal count
        trials = []
        compatible = {1: [(i,) for i in models]}
        pairs = []
        for size in range(2, len(models) + 1):
            prior = set(compatible[size - 1])
            if len(prior) < size:
                break
            compatible[size] = []
            for names in combinations(models, size):
                if not all(sub in prior for sub in combinations(names, size - 1)):
                    continue
                counts = [len(models[i]) for i in names]
                check(
                    sum(max(len(piece.point) for piece in models[i]) for i in names) <= 160,
                    "Слишком много неизвестных в совместной задаче",
                )
                cases = []
                for ind in product(*(range(n) for n in counts)):
                    count += 1
                    check(
                        count <= 8192,
                        "Слишком много комбинаций в плане. Сократите бюджет или набор моделей",
                    )
                    parts = [models[i][j] for i, j in zip(names, ind, strict=True)]
                    record = agreement(p.probes, batch, parts, proof)
                    cases.append({"pieces": list(ind), **record})
                    if Q(record["scale"]) == 0 or (size > 2 and Q(record["scale"]) <= 1):
                        break
                best = min(range(len(cases)), key=lambda k: Q(cases[k]["scale"]))
                value = Q(cases[best]["scale"])
                if size == 2:
                    pairs.append(value)
                if value <= 1:
                    compatible[size].append(names)
                trials.append(
                    {"models": list(names), "cases": cases, "witness": best, "overlap": value <= 1}
                )
        worst = max(k for k, v in compatible.items() if v)
        return {
            "probes": list(batch),
            "cost": cost,
            "worst": worst,
            "survivors": list(map(list, compatible[worst])),
            "separated": sum(v > 1 for v in pairs),
            "scales": strings(sorted(pairs)),
            "tests": trials,
        }

    for size in range(1, len(available) + 1):
        for batch in combinations(available, size):
            cost = sum(p.probes[k].cost for k in batch)
            if cost + p.spent <= p.budget:
                plans.append(evaluate(batch, cost))
    if not plans:
        return plans, None

    def order(plan):
        return (
            plan["worst"],
            -plan["separated"],
            tuple(-Q(x) for x in plan["scales"]),
            plan["cost"],
            plan["probes"],
        )

    best = min(range(len(plans)), key=lambda i: order(plans[i]))
    picked = plans[best]
    return plans, {
        "selected": picked["probes"],
        "index": best,
        "cost": picked["cost"],
        "worst": picked["worst"],
        "separated": picked["separated"],
        "critical": picked["scales"][0],
    }


def priorities(active, plans):
    """Cheapest decisive test per model, if it exists under the remaining budget."""
    targets = []
    for i in active:
        options = []
        for j, plan in enumerate(plans):
            margin = min(
                Q(g["cases"][g["witness"]]["scale"])
                for g in plan["tests"]
                if len(g["models"]) == 2 and i in g["models"]
            )
            if margin > 1:
                options.append((plan["cost"], -margin, plan["probes"], j))
        if options:
            cost, negative, batch, j = min(options)
            targets.append(
                {"model": i, "cost": cost, "probes": batch, "index": j, "critical": str(-negative)}
            )
    return sorted(targets, key=lambda x: (x["cost"], -Q(x["critical"]), x["model"]))


def simplify(p, models, plan, denominator, proof=None):
    """Round a separating direction, then re-certify it on every piece of each side."""
    from .cone import Unbounded

    out = []
    for test in plan["tests"]:
        if len(test["models"]) != 2 or test["overlap"]:
            continue
        record = test["cases"][test["witness"]]
        w = {
            k: Q(t).limit_denominator(denominator) for k, t in record["contrast"]["weights"].items()
        }
        error = sum(abs(v) * p.probes[k].error for k, v in w.items())
        result = {
            "models": test["models"],
            "weights": {k: str(v) for k, v in w.items()},
            "error": str(error),
            "separates": False,
        }
        out.append(result)
        sides = []
        try:
            for i, s in zip(test["models"], (-1, 1), strict=True):
                side = []
                for cell in models[i]:
                    goal = tuple(
                        s * dot(w.values(), col)
                        for col in zip(*(cell.signals[k] for k in w), strict=True)
                    )
                    sol = linear(cell.rows, goal)
                    side.append(sol)
                    if proof:
                        prices = unpack(sol["dual"], len(cell.rows))
                        proof.unique(
                            cell.rows,
                            goal,
                            Q(sol["value"]),
                            [prices.get(k, Q(0)) for k in range(len(cell.rows))],
                        )
                sides.append(side)
        except Unbounded:
            result["unbounded"] = True
            continue
        first, second = (
            -max(Q(r["value"]) for r in sides[0]),
            max(Q(r["value"]) for r in sides[1]),
        )
        t = (first - second) / (2 * error)
        result.update(
            first_min=str(first),
            second_max=str(second),
            threshold=str((first + second) / 2),
            separates=t > 1,
            margin=str(t),
            extrema=sides,
        )
        if proof and t > 0:
            proof.gap(first, second, error, t)
    return out
