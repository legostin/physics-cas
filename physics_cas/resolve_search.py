"""Design groups of observations that expose departures from a null law."""

from fractions import Fraction as Q

from . import lab
from . import repair_fit as lp
from .contrast import dot
from .resolve_bounds import denominator, indexing, interval, null_point
from .resolve_models import check, joint_rows, paired, portfolios, read
from .resolve_relations import describe

FORMAT = "physics-cas/resolve/1"


def radius(domain):
    if domain["range"] is None:
        return None
    return max(map(abs, map(Q, domain["range"])))


def key(bound):
    return (1, Q(0)) if bound is None else (0, bound)


def obstruction(p, goal, domain, ids):
    """One indistinguishable pair bounds all portfolios that cannot break it."""
    split = len(p.names)
    if domain["range"] is None:
        d = tuple(map(Q, domain["ray"]))
        delta = tuple(x - y for x, y in zip(d[:split], d[split:], strict=True))
        breakers = [i for i, q in enumerate(p.probes) if dot(q.form.row, delta)]
        shared = None
    else:
        edge = max(domain["edges"], key=lambda e: abs(Q(e["value"])))
        pair = tuple(map(Q, edge["point"]))
        x, z = pair[:split], pair[split:]
        check(goal.at(z) == 0 and abs(goal.at(x)) == radius(domain))
        breakers = []
        shared = {}
        for i, q in enumerate(p.probes):
            a, b = q.form.at(x), q.form.at(z)
            if abs(a - b) > 2 * q.width:
                breakers.append(i)
            elif i in ids:
                shared[q.name] = str((a + b) / 2)
    check(not set(ids).intersection(breakers))
    return breakers, shared


def plan(p, goal, base, options, saved=None):
    # Each portfolio's score is the largest |effect| still confusable with zero.
    # A witness for one portfolio gives a lower bound for every other portfolio
    # whose probes cannot distinguish that pair. Prefer lower cost on ties.
    bounds = [key(Q(0))] * len(options)
    tried = {}
    trials = []
    while True:
        i = min(range(len(options)), key=bounds.__getitem__)
        if i in tried:
            break
        check(len(trials) < 512, "Больше 512 задач для одного эффекта. Сузьте бюджет")
        cost, _, ids = options[i]
        rows = paired(p, goal, ids)
        prior = None if saved is None else saved["trials"][len(trials)]["domain"]
        check(saved is None or isinstance(prior, dict))
        proof = interval(rows, goal.pad(), base + base, prior)
        blockers, shared = obstruction(p, goal, proof, ids)
        blocked = set(blockers)
        value = radius(proof)
        score = key(value)
        check(bounds[i] <= score)
        improved = 0
        for j, (_, _, other) in enumerate(options):
            if not blocked.intersection(other) and bounds[j] < score:
                bounds[j] = score
                improved += 1
        tried[i] = len(trials)
        trials.append(
            {
                "probes": [p.probes[k].name for k in ids],
                "cost": cost,
                "domain": proof,
                "hidden": None if value is None else str(value),
                "common": shared,
                "breakers": [p.probes[k].name for k in blockers],
                "raised": improved,
            }
        )
    win = trials[tried[i]]
    return {
        "structure": describe(p, options[i][2]),
        "count": len(options),
        "index": tried[i],
        "trials": trials,
        "selected": win["probes"],
        "cost": win["cost"],
        "hidden": win["hidden"],
    }


def contrast(rows, goal, domain):
    """A one-sided tight estimator for each end, if the denominator is constant."""
    if any(goal.bottom.row) or domain["range"] is None:
        return None
    out = []
    for sign, edge in zip((-1, 1), domain["edges"], strict=True):
        d = goal.bottom.offset
        w = {i: sign * v / d for i, v in lp.unpack(edge["dual"], len(rows)).items()}
        bias = goal.top.offset / d - sum(v * rows[i].fixed for i, v in w.items())
        center = bias + sum(v * rows[i].y for i, v in w.items())
        width = sum(abs(v) * rows[i].width for i, v in w.items())
        check(center + sign * width == Q(edge["value"]))
        out.append(
            {
                "bias": str(bias),
                "weights": {rows[i].name: str(v) for i, v in w.items()},
                "center": str(center),
                "error": str(width),
            }
        )
    return out


def run(spec, saved=None):
    p = read(spec)
    data = p.data
    ids = indexing(data)
    fit = lp.fit(data, ids) if saved is None else saved["fit"]
    lp.validate_fit(data, ids, fit)
    result = {"format": FORMAT, "input": spec, "fit": fit, "structure": describe(p), "effects": {}}
    if "conflict" in fit:
        return result
    options = portfolios(p)
    for name, goal in p.effects.items():
        old = None if saved is None else saved["effects"][name]
        if saved is not None:
            check(
                isinstance(old, dict)
                and isinstance(old["denominator"], dict)
                and isinstance(old["prior"], dict)
            )
        positive = denominator(data, goal.bottom, None if old is None else old["denominator"])
        prior = interval(data, goal, fit["point"], None if old is None else old["prior"])
        base = null_point(data, goal, prior, fit["point"])
        design = None
        if base is not None and p.probes:
            if old is not None:
                check(isinstance(old["design"], dict))
            design = plan(p, goal, base, options, None if old is None else old["design"])
        result["effects"][name] = {
            "prior": prior,
            "null": base,
            "denominator": positive,
            "contrast": contrast(data, goal, prior),
            "design": design,
        }
    if p.joint:
        rows = joint_rows(p)
        result["joint"] = lp.fit(rows, ids) if saved is None else saved["joint"]
        lp.validate_fit(rows, ids, result["joint"])
    return result


def audit(report):
    result = run(report["input"], report)
    check(lab.encode(result) == lab.encode(report), "Сертификаты не подтверждают отчёт resolve")
    return result
