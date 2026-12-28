"""Affine matter responses with common parameters and a signed common amplitude."""

import re
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product

from .contrast import dot
from .levels_models import difference, number

SIDES = ("left", "right")
DESIGNS = ("sign", "gap", "raw")


def check(ok, message="Проверьте данные для выбора составов"):
    if not ok:
        raise ValueError(message)


def named(k):
    return isinstance(k, str) and re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]{0,39}", k)


def interval(t):
    check(isinstance(t, list) and len(t) == 2)
    a, b = map(number, t)
    check(a <= b)
    return (a,) if a == b else (a, b)


def component(names, d):
    check(isinstance(d, dict) and set(d) <= set(names))
    v = tuple(number(d.get(k, 0)) for k in names)
    check(min(v) >= 0 and sum(v) == 1, "Проверьте массовые доли")
    return v


def sparse(names, values):
    return {k: str(v) for k, v in zip(names, values, strict=True) if v}


def contrast(catalog, key):
    check(isinstance(key, (tuple, list)) and len(key) == 2 and key[0] != key[1])
    check(all(isinstance(k, str) and k in catalog for k in key))
    return difference(*(catalog[k] for k in key))


@dataclass(frozen=True)
class Corner:
    side: str
    direction: int
    point: tuple
    values: tuple
    base: Q


@dataclass(frozen=True)
class Model:
    names: tuple
    catalog: dict
    parameters: tuple
    coefficients: tuple
    ref: tuple
    corners: tuple
    rounding: tuple
    triples: bool

    def evaluate(self, x):
        return tuple(dot(a, (1, *x)) for a in self.coefficients)

    def ratios(self, w):
        return tuple(dot(w, c.values) / c.base for c in self.corners)


def compile_model(data):
    check(isinstance(data, dict))
    fields = {"basis", "parameters", "reference", *SIDES}
    check(fields <= data.keys() <= fields | {"alloys", "rounding", "readings", "triples"})
    params = data["parameters"]
    check(isinstance(params, list) and len(params) <= 6 and all(map(named, params)))
    check(len(set(params)) == len(params))
    d = data["basis"]
    check(isinstance(d, dict) and 2 <= len(d) <= 12 and all(map(named, d)))
    names = tuple(sorted(d))
    check(all(isinstance(v, list) and len(v) == 1 + len(params) for v in d.values()))
    coefficients = tuple(tuple(map(number, d[k])) for k in names)
    alloys = data.get("alloys", {})
    check(isinstance(alloys, dict) and len(alloys) <= 12 and all(map(named, alloys)))
    check(not (alloys.keys() & d.keys()))
    catalog = {i: tuple(Q(i == j) for j in names) for i in names}
    catalog.update({i: component(names, w) for i, w in sorted(alloys.items())})
    ref = contrast(catalog, data["reference"])
    triples = data.get("triples", False)
    check(type(triples) is bool and (not triples or len(catalog) <= 10))
    rounding = data.get("rounding", [])
    check(isinstance(rounding, list) and len(rounding) <= 12)
    check(all(type(n) is int and 1 <= n <= 10**9 for n in rounding))
    check(len(set(rounding)) == len(rounding))
    corners = []
    for side, sign in zip(SIDES, (-1, 1), strict=True):
        box = data[side]
        check(isinstance(box, list) and len(box) == len(params))
        for x in product(*map(interval, box)):
            v = tuple(dot(a, (1, *x)) for a in coefficients)
            base = dot(ref, v)
            check(base > 0, "Отклик опорной пары должен быть строго положительным во всех углах")
            corners.append(Corner(side, sign, x, v, base))
    return Model(
        names, catalog, tuple(params), coefficients, ref, tuple(corners), tuple(rounding), triples
    )


def limits(model, w):
    ratios = model.ratios(w)
    bounds = {}
    for side in SIDES:
        v = [a for a, c in zip(ratios, model.corners, strict=True) if c.side == side]
        bounds[side] = min(v), max(v)
    return bounds


def distance(x, y):
    """Sharp common-orientation L-infinity distance with |reference| >= 1."""
    if y[1] < x[0]:
        d, points = distance(y, x)
        return d, points[::-1]
    if y[0] <= x[1]:
        z = max(x[0], y[0])
        return Q(0), [(Q(1), z)] * 2
    u, v = x[1], y[0]
    # Scales can only increase. Increasing the smaller absolute slope's
    # scale closes the secondary gap at a cost in the reference coordinate.
    if u >= 0:
        a, b = (1 + v) / (1 + u), Q(1)
    elif v <= 0:
        a, b = Q(1), (1 - u) / (1 - v)
    else:
        a = b = Q(1)
    d = max(abs(a - b), abs(a * u - b * v))
    check(d == (v - u) / (1 + max(Q(0), u, -v)))
    return d, [(a, a * u), (b, b * v)]


def catalog_pairs(model):
    results = []
    for pair in combinations(sorted(model.catalog), 2):
        w = contrast(model.catalog, pair)
        b = limits(model, w)
        d, match = distance(*(b[k] for k in SIDES))
        results.append(
            {
                "pair": list(pair),
                "ratios": {k: list(map(str, v)) for k, v in b.items()},
                "match": [list(map(str, p)) for p in match],
                "distance": str(d),
                "noise": str(min(Q(1), d / 2)),
            }
        )
    return sorted(results, key=lambda r: -Q(r["noise"]))
