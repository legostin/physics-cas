"""Independent finite cross-check of the TW extrapolation, given the optimal face."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod

import sympy as sp

from .campaign_inputs import FACTORS
from .latent_inputs import LINES
from .revise_inputs import ERR, GAMMA, X361, options


def require(ok):
    if not ok:
        raise ArithmeticError("Проверка исследования 062 не прошла")


def crosscheck(report):
    """Use only the certified normal, three fixed corrections and the face direction.
    Intersect the remaining coordinate directly with the row and minimax bands.
    Solve all 14 choose 4 systems without the search engine's basis or LP code.
    """
    tw = report["results"]["TW"]
    layer = tw["layers"]["degree2"]
    sparse = tw["sparse"]
    require(len(layer["active"]) == 1)
    point = list(map(Q, layer["branches"][layer["active"][0]]["point"]))
    (directions,) = sparse["directions"]
    (direction,) = directions
    require(list(map(Q, direction[:4] + direction[-1:])) == [0] * 5)
    b = sp.Matrix([list(map(Q, v)) for v in layer["basis"]]).T
    only = b * sp.Matrix(list(map(Q, direction[4:-1])))
    require([k for k, x in zip(report["rows"], only, strict=True) if x] == ["nm467"])
    u = point[:4]
    require(u[0] > 0)
    t = point[-1]
    shifts = dict(zip(report["rows"], map(Q, b * sp.Matrix(point[4:-1])), strict=True))
    require(shifts["nm411"] == shifts["nm436"] and shifts["mass"] == 0)
    _, y, e = LINES["nm467"]
    x = Q(FACTORS["TW"]["nm467"])
    offset = sum(a * Q(v) for a, v in zip(u, y, strict=True)) - x
    noise = sum(abs(a) * Q(v) for a, v in zip(u, e, strict=True))
    lo, hi = max(-t * abs(x), offset - noise), min(t * abs(x), offset + noise)
    require(lo <= shifts["nm467"] <= hi)
    names = ["nm411", "nm431", "nm578", "nm467"]
    target = sp.Matrix([shifts[r] for r in names[:3]] + [0])
    cfg = options()
    states = {k: list(map(int, v)) for k, v in cfg["states"].items()}
    columns = {}
    for n in [1, 2]:
        for powers in combinations_with_replacement(range(4), n):

            def evaluate(key, powers=powers):
                return prod(states[key][i] for i in powers)

            a = [cfg["features"][j] for j in powers]
            name = a[0] + "^2" if n == 2 and a[0] == a[1] else "*".join(a)
            edges = [cfg["edges"][k] for k in names] + [["n", "nd"]]
            columns[name] = [evaluate(j) - evaluate(i) for i, j in edges]
    require(len(columns) == 14)
    # Every smaller independent support extends to a rank-three triple.
    triples = 0
    for labels in combinations(columns, 3):
        mat = sp.Matrix([columns[k][:4] for k in labels])
        if mat.rank() != 3:
            continue
        triples += 1
        (normal,) = mat.nullspace()
        c = normal.dot(target)
        require(c != 0 if not normal[3] else not lo <= -c / normal[3] <= hi)

    # Project each directly inverted basis on the held-out edge.
    fixed = Q(X361) - sum(a * 1000 * Q(v) for a, v in zip(u[1:], GAMMA[1:], strict=True))
    width = sum(abs(a) * 10 * v for a, v in zip(u[1:], ERR[1:], strict=True))
    tol = t * Q(X361)
    intervals = {}
    for labels in combinations(columns, 4):
        mat = sp.Matrix([columns[k] for k in labels])
        if mat[:, :4].det() == 0:
            continue
        weights = mat[:, :4].inv() * mat[:, 4]
        a, b = sorted(Q(weights.dot(target) + weights[3] * z) for z in (lo, hi))

        def span(low, high):
            if low > high:
                return []
            return [[str((fixed + low - width) / u[0]), str((fixed + high + width) / u[0])]]

        intervals[labels] = (span(a, b), span(max(a, -tol), min(b, tol)))
    count = 0
    for family in sparse["families"]:
        for combo in family["equations"]:
            require(intervals.pop(tuple(combo)) == (family["prediction"], family["uniform"]))
            count += 1
    require(not intervals and count == 171)
    return {
        "monomials": len(columns),
        "independent_triples_excluded": triples,
        "independent_quadruples_checked": count,
        "correction467": [str(lo), str(hi)],
    }
