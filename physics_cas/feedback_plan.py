"""Minimax portfolios. Two admissible systems may share one noisy outcome."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .contrast import dot
from .feedback_models import check, unit
from .repair_models import Band


def paired(p, selected):
    zero = (Q(0),) * len(p.ids)
    rows = []
    for r in p.data:
        for v in (r.row + zero, zero + r.row):
            rows.append(Band(r.name, v, Q(0), r.residual, r.width))
    for i in selected:
        q = p.probes[i]
        rows.append(Band(q.name, q.row + tuple(-v for v in q.row), Q(0), Q(0), 2 * q.width))
    return rows


def span(p, rows, j, saved):
    n = len(p.ids)
    ids = tuple(range(2 * n))
    obj = unit(n, j)
    goal = obj + tuple(-v for v in obj)
    # The two worlds are exchangeable, so only maximize positive differences.
    edge = lp.extreme(rows, ids, goal) if saved is None else saved
    point = lp.validate_point(rows, ids, edge["point"], Q(1))
    w = lp.unpack(edge["dual"], len(rows))
    v, t = lp.interval(rows, w)
    check(all(lp.column(rows, w, i) == a for i, a in enumerate(goal)))
    check(dot(goal, point) == Q(edge["bound"]) == v + t >= 0)
    return edge


def design(p, saved=None):
    if not p.probes:
        return None
    options = p.options()
    lower = [dict.fromkeys((p.names[j] for j in p.edges), Q(0)) for _ in options]

    def objective(i):
        return tuple(sorted(lower[i].values(), reverse=True))

    evaluated = {}
    trials = []
    while True:
        # Options are sorted by cost, then size and input order.
        i = min(range(len(options)), key=objective)
        if i in evaluated:
            break
        cost, _, ids = options[i]
        rows = paired(p, ids)
        estimates = {}
        for j in p.edges:
            name = p.names[j]
            old = None if saved is None else saved["trials"][len(trials)]["spans"][name]
            check(saved is None or isinstance(old, dict))
            estimates[name] = span(p, rows, j, old)
        worst = max(estimates, key=lambda k: Q(estimates[k]["bound"]))
        score = Q(estimates[worst]["bound"])
        witnesses = {}
        for name, edge in estimates.items():
            value = Q(edge["bound"])
            check(value >= lower[i][name])
            xy = tuple(map(Q, edge["point"]))
            x, y = xy[: len(p.ids)], xy[len(p.ids) :]
            breaks = []
            shared = {}
            for j, q in enumerate(p.probes):
                a, b = dot(q.row, x), dot(q.row, y)
                if abs(a - b) > 2 * q.width:
                    breaks.append(j)
                elif j in ids:
                    shared[q.name] = str((a + b) / 2)
            check(not set(ids).intersection(breaks))
            for k, (_, _, js) in enumerate(options):
                if not set(js).intersection(breaks):
                    lower[k][name] = max(lower[k][name], value)
            witnesses[name] = {"shared": shared, "breakers": [p.probes[j].name for j in breaks]}
        evaluated[i] = len(trials)
        trials.append(
            {
                "selected": [p.probes[j].name for j in ids],
                "cost": cost,
                "diameter": str(score),
                "worst": worst,
                "spans": estimates,
                "witnesses": witnesses,
            }
        )
    best = trials[evaluated[i]]
    return {
        "selected": best["selected"],
        "diameter": best["diameter"],
        "index": evaluated[i],
        "options": len(options),
        "trials": trials,
    }
