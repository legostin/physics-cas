"""All exact internal edge supports, with a common feasible matrix for each."""

from fractions import Fraction as Q
from itertools import combinations

from . import repair_fit as lp
from .feedback_models import check, unit
from .repair_models import Band


def fit(rows, ids, saved):
    result = lp.fit(rows, ids) if saved is None else saved["fit"]
    lp.validate_fit(rows, ids, result)
    return result


def projection(rows, ids, goal, saved):
    proof = lp.bounds(rows, ids, goal) if saved is None else saved["proof"]
    lp.validate_bounds(rows, ids, goal, proof)
    return {"range": list(map(str, lp.endpoints(proof))), "proof": proof}


def support(p, mask):
    return tuple(i for i in p.ids if i not in p.edges or mask & (1 << p.edges.index(i)))


def graph(p, mask, base, saved):
    ids = support(p, mask)
    active = [j for j in p.edges if j in ids]
    info = base if ids == p.ids else fit(p.data, ids, saved)
    result = {"edges": [p.names[j] for j in active], "fit": info, "possible": False}
    if "conflict" in info:
        return result
    # A finite union of proper hyperplanes cannot cover a convex set
    # unless one of them contains it. Construct the joint witness.
    x = tuple(map(Q, info["point"]))
    used = []
    result["moves"] = {}
    for j in active:
        k = ids.index(j)
        if not x[k]:
            name = p.names[j]
            old = None if saved is None else saved["moves"][name]
            check(saved is None or isinstance(old, dict))
            piece = projection(p.data, ids, unit(len(ids), k), old)
            result["moves"][name] = piece
            l, h = map(Q, piece["range"])
            if l == h == 0:
                result["forced_zero"] = name
                return result
            other = tuple(map(Q, piece["proof"][int(h != 0)]["point"]))
            for a in range(1, len(used) + 2):
                y = tuple((a * v + w) / (a + 1) for v, w in zip(x, other, strict=True))
                if all(y[i] for i in used):
                    x = y
                    break
            check(x[k])
        used.append(k)
    full = [Q(0)] * len(p.names)
    for i, v in zip(ids, x, strict=True):
        full[i] = v
    raw = list(map(str, full))
    lp.validate_point(p.data, p.ids, raw, Q(1))
    check([j for j in p.edges if full[j]] == active)
    result.update(possible=True, point=raw)
    return result


def symmetric(p):
    rows = list(p.data)
    for i, j in combinations(range(len(p.fields)), 2):
        ij, ji = p.index(i, j), p.index(j, i)
        row = tuple(Q(int(k == ij) - int(k == ji)) for k in p.ids)
        rows.append(Band(f"sym{i}{j}", row, Q(0), Q(0), Q(0)))
    return tuple(rows)
