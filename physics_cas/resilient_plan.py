"""Min-cost nonadaptive tests via adversarial pairs and group-count cuts."""

import heapq
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement

from .contrast import dot
from .resilient_fit import cover, objective
from .resilient_models import TRUST, check


def competing(p, models):
    pairs = combinations if p.tolerance is None else combinations_with_replacement
    return pairs(models, 2)


def witness(p, supports, node):
    fit = node["fit"]
    if "conflict" in fit:
        return None
    x = tuple(map(Q, fit["point"]))
    if p.tolerance is not None:
        if "ray" in node:
            g = objective(p, supports)
            ray = tuple(map(Q, node["ray"]))
            t = (p.tolerance + 1 - dot(g, x)) / dot(g, ray)
            x = tuple(a + t * b for a, b in zip(x, ray, strict=True))
        else:
            edge = next((e for e in node["bounds"] if e and Q(e["bound"]) > p.tolerance), None)
            if not edge:
                return None
            x = tuple(map(Q, edge["point"]))
    n = len(supports[0])
    return {
        "supports": [list(ids) for ids in supports],
        "ignored": node["ignored"],
        "points": [list(map(str, s)) for s in (x[:n], x[n:])],
    }


def cut(p, models, selected, pair):
    """Validate a counterexample directly, without running the separation oracle."""
    supports = [tuple(ids) for ids in pair["supports"]]
    check(len(supports) == 2 and all(ids in models for ids in supports))
    check(p.tolerance is not None or supports[0] != supports[1])
    xs = []
    failed = []
    eligible = {item.group for item in p.data + p.menu} - {TRUST}
    for ids, vec, raw in zip(supports, pair["points"], pair["ignored"], strict=True):
        check(
            len(vec) == len(ids)
            and raw == sorted(set(raw))
            and len(raw) <= p.faults
            and set(raw) <= eligible
        )
        x = [Q(0)] * len(p.names)
        for i, v in zip(ids, vec, strict=True):
            x[i] = Q(v)
        for item in p.data:
            r = item.band
            check(item.group in raw or abs(dot(r.row, x) - r.residual) <= r.width)
        xs.append(x)
        failed.append(set(raw))
    values = [dot(p.target, x) for x in xs]
    check(p.tolerance is None or abs(values[1] - values[0]) > p.tolerance)
    blockers = []
    common = {}
    for i, item in enumerate(p.menu):
        g, r = item.group, item.band
        a, b = [dot(x, r.row) + r.fixed for x in xs]
        if g not in failed[0] and g not in failed[1] and abs(a - b) > 2 * r.width:
            blockers.append(i)
        elif i in selected:
            common[r.name] = str(b if g in failed[0] else a if g in failed[1] else (a + b) / 2)
    check(len(common) == len(selected))
    # Spending the two remaining fault budgets on distinct separating groups
    # makes all measurements compatible unless more such groups are selected.
    need = 1 + 2 * p.faults - sum(map(len, failed))
    return {
        "pair": pair,
        "targets": list(map(str, values)),
        "common": common,
        "blockers": blockers,
        "need": need,
    }


def cheapest(p, cuts):
    """Exact weighted hitting problem. Equal-cost ties use the menu order."""
    todo = [(0, ())]
    seen = {()}
    while todo:
        cost, plan = heapq.heappop(todo)
        branches = None
        for c in cuts:
            groups = {p.menu[i].group for i in plan if i in c["blockers"]}
            if TRUST in groups or len(groups) >= c["need"]:
                continue
            options = [i for i in c["blockers"] if p.menu[i].group not in groups]
            possible = {p.menu[i].group for i in options}
            if TRUST not in possible and len(groups) + len(possible) < c["need"]:
                return None
            if branches is None or len(options) < len(branches):
                branches = options
        if branches is None:
            return plan
        for j in branches:
            action = tuple(sorted((*plan, j)))
            if action not in seen:
                check(len(seen) < 200000, "Слишком много вариантов плана")
                seen.add(action)
                heapq.heappush(todo, (cost + p.menu[j].cost, action))
    return None


def design(p, models, saved=None):
    cuts = []
    while True:
        plan = cheapest(p, cuts)
        if plan is None:
            result = {"status": "impossible", "cuts": cuts}
            break
        proof = []
        if saved is not None and len(cuts) < len(saved["cuts"]):
            pair = saved["cuts"][len(cuts)]["pair"]
        else:
            pair = None
            for supports in competing(p, models):
                nodes = []
                old = saved["proof"][len(proof)]["nodes"] if saved is not None else None
                for node in cover(p, supports, plan, old):
                    pair = witness(p, supports, node)
                    if pair:
                        break
                    nodes.append(node)
                if pair:
                    break
                proof.append({"supports": [list(ids) for ids in supports], "nodes": nodes})
        if not pair:
            result = {
                "status": "guaranteed",
                "cuts": cuts,
                "proof": proof,
                "selected": [p.menu[i].band.name for i in plan],
                "cost": sum(p.menu[i].cost for i in plan),
            }
            break
        check(saved is None or len(cuts) < len(saved["cuts"]), "План допускает контрпример")
        cuts.append(cut(p, models, plan, pair))
        check(len(cuts) <= 2048, "Слишком много контрпримеров")
    return result
