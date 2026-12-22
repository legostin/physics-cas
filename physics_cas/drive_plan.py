"""Choose a portfolio before exposing data. A device can be a reference reading."""

from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from .drive_fit import group, groups, old
from .drive_models import check


def relation(a, b):
    # H_m = C adj(P_m) C^T / det(P_m). Equality and collinearity
    # both reduce to polynomial identities of degree <= 2(n_a+n_b)-2.
    n = len(a)
    check(n == len(b))
    diff = next((i for i in range(n) if a[i] != b[i]), None)
    if diff is None:
        return {"kind": "equal"}
    zero = sp.zeros(*a[0].shape)
    for k in range(n):
        cross = sum((a[j] * b[k - j][0, 0] - b[j] * a[k - j][0, 0] for j in range(k + 1)), zero)
        if cross != zero:
            i, j = next((i, j) for i in range(cross.rows) for j in range(cross.cols) if cross[i, j])
            return {
                "kind": "distinct",
                "first": diff,
                "order": k,
                "entry": [i, j],
                "value": str(cross[i, j]),
            }
    return {"kind": "proportional", "first": diff}


def classes(p, moments):
    aliases = {}
    series = []
    for i, a in enumerate(p.models):
        aliases[a.name] = a.name
        for b in p.models[:i]:
            n = 2 * (a.mass.rows + b.mass.rows) - 1
            r = relation(moments[b.name][:n], moments[a.name][:n])
            if r["kind"] == "equal":
                aliases[a.name] = aliases[b.name]
            series.append({"left": b.name, "right": a.name, **r})
    return {"representatives": [k for k, v in aliases.items() if k == v], "pairs": series}


def plan(p, blocks, names, saved):
    if len(names) < 2 or not p.budget:
        return None
    by_name = {d.label: d for d in p.devices}
    trials = []
    proofs = []
    indices = {}
    scores = []
    for cost, _, labels in p.plans():
        subset = [by_name[k] for k in labels]
        pairings = []
        for l, r in combinations(names, 2):
            ids = []
            for ds in groups(subset).values():
                key = (l, r, tuple(d.label for d in ds))
                if key not in indices:
                    i = indices[key] = len(proofs)
                    check(i < 1024, "Уменьшите число кандидатов или вариантов измерений")
                    item = group(p, ds, blocks, l, r, old(saved, "proofs", i))
                    proofs.append({"left": l, "right": r, "devices": list(key[2]), **item})
                ids.append(indices[key])
            i = max(ids, key=lambda j: Q(proofs[j]["distance"]))
            threshold = Q(proofs[i]["distance"]) / 2
            pairings.append(
                {
                    "left": l,
                    "right": r,
                    "groups": ids,
                    "active": i,
                    "threshold": str(threshold),
                    "separated": threshold > p.error,
                }
            )
        scores.append(sorted(Q(row["threshold"]) for row in pairings))
        trials.append({"devices": list(labels), "cost": cost, "pairs": pairings})
    if not trials:
        return None
    # Plans are already ordered by cost, size, and device labels.
    idx = max(range(len(trials)), key=lambda i: scores[i])
    return {
        "selected": trials[idx]["devices"],
        "index": idx,
        "threshold": str(scores[idx][0]),
        "guaranteed": scores[idx][0] > p.error,
        "trials": trials,
        "proofs": proofs,
    }
