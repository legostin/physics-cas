"""Exact separation for a positive linear index followed by an unknown response."""

from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise

from .cone import maximize
from .contrast import Limit, dot
from .index_models import SHAPES, check


@dataclass(frozen=True)
class Cut:
    source: tuple
    row: tuple
    strict: bool

    def report(self, price):
        return {
            "source": list(self.source),
            "row": list(map(str, self.row)),
            "strict": self.strict,
            "price": str(price),
        }


def subtract(a, b, t):
    return tuple(x - t * y for x, y in zip(a, b, strict=True))


def priors(p, support):
    unit = {k: tuple(Q(i == k) for i in p.features) for k in p.features}
    first = p.features[0]
    if any(k in support for k in p.bounds):
        yield Cut(("anchor", first), unit[first], True)
    for k, (l, h) in p.bounds.items():
        if k in support:
            yield Cut(("min", k), subtract(unit[k], unit[first], l), False)
            yield Cut(("max", k), tuple(-x for x in subtract(unit[k], unit[first], h)), False)


def comparison(shape, high, low):
    """A lower reading at high's right endpoint vs an upper at low's left."""
    a, b = SHAPES[shape]
    ratio = high.lo / low.hi
    strict = b is None
    if ratio > 1:
        t = Q(1) if strict else ratio ** (2 // b)
    else:
        check(a > 0)
        t = ratio ** (2 // a)
    return Cut(("pair", high.name, low.name), subtract(high.right, low.left, t), strict)


class Envelope:
    """Fast exact queries of the least squared response forced by all lower data.

    For unconstrained slope, the lower step bound is attained at its knots.
    Linear interpolation of the squared knot values ensures continuity.
    """

    def __init__(self, shape, points):
        a, b = SHAPES[shape]
        self.a, self.b = a, b
        data = sorted(points, key=lambda e: e[0])
        self.x = [t for t, _ in data]
        self.left = []
        self.right = []
        best = (Q(0), None)
        for t, r in data:
            score = r.lo**2 / t**a
            if score > best[0]:
                best = score, r
            self.left.append(best)
        best = (Q(0), None)
        if b is not None:
            for t, r in reversed(data):
                score = r.lo**2 / t**b
                if score > best[0]:
                    best = score, r
                self.right.append(best)
        self.right.reverse()

    def at(self, t):
        k = bisect_right(self.x, t)
        value, row = self.left[k - 1] if k else (Q(0), None)
        value *= t**self.a
        if self.b is not None and k < len(self.x):
            v, r = self.right[k]
            if v * t**self.b > value:
                return v * t**self.b, r
        return value, row


def separate(rows, shape, weights):
    """Return a violated homogeneous halfspace or a continuous curve per group."""
    groups = defaultdict(list)
    for r in rows:
        l = dot(weights, r.left)
        if l <= 0:
            return Cut(("positive", r.name), r.left, True)
        groups[r.group].append((l, dot(weights, r.right), r))
    curves = {}
    worst = Q(1)
    failure = None
    for group, data in groups.items():
        env = Envelope(shape, [(h, r) for _, h, r in data])
        # The floor supplies positive values to the left of the first step.
        floor = min(r.lo for _, _, r in data) ** 2 if env.b is None else Q(0)
        knots = {}
        for l, h, r in data:
            value, origin = env.at(l)
            score = value / r.hi**2
            if score > worst:
                worst = score
                failure = comparison(shape, origin, r)
            knots[l] = max(value, floor)
            knots[h] = max(env.at(h)[0], floor)
        curves[group] = sorted(knots.items())
    if failure:
        return failure
    return curves


def evaluate(shape, knots, t):
    """Squared frozen response, including a declared extrapolation at both ends."""
    a, _ = SHAPES[shape]
    k = bisect_right(knots, t, key=lambda p: p[0])
    if k == 0 or k == len(knots):
        x, y = knots[k - 1 if k else 0]
        return y * (t / x) ** a
    x, y = knots[k - 1]
    u, v = knots[k]
    if shape == "monotone":
        return y + (v - y) * (t - x) / (u - x)
    # For finite slope bounds, the maximum of the two extremal power rays
    # through the neighbouring knots gives an exact continuous interpolant.
    b = SHAPES[shape][1]
    return max(y * (t / x) ** a, v * (t / u) ** b)


def verify_witness(rows, shape, weights, curves, gains=None):
    """Validate the knot certificate directly, without running the separator."""
    a, b = SHAPES[shape]
    for knots in curves.values():
        check(knots and all(min(x, y) > 0 for x, y in knots))
        for (x, y), (u, v) in pairwise(knots):
            check(x < u and y * u**a <= v * x**a and (b is None or v * x**b <= y * u**b))
    for r in rows:
        l, h = dot(weights, r.left), dot(weights, r.right)
        gain = gains[r.group] if gains else Q(1)
        knots = curves["joint" if gains else r.group]
        check(l > 0 and evaluate(shape, knots, l) <= gain * r.hi**2)
        check(evaluate(shape, knots, h) >= gain * r.lo**2)


def solve(p, support, shape, rows):
    """Strict homogeneous inequalities can simultaneously be scaled to ≥1."""
    active = [p.features.index(k) for k in support]
    cuts = list(priors(p, support))
    weights = tuple(Q(k in support) for k in p.features)
    for step in range(256):
        if cuts:
            cols = [tuple(-c.row[i] for c in cuts) for i in active]
            sol = maximize(cols, [-int(c.strict) for c in cuts], [-1] * len(cols))
            if not sol.feasible:
                core = [(c, v) for c, v in zip(cuts, sol.prices, strict=True) if v]
                check(any(c.strict for c, v in core) and all(v > 0 for c, v in core))
                check(all(sum(c.row[i] * v for c, v in core) <= 0 for i in active))
                return {"status": "excluded", "conflict": [c.report(v) for c, v in core]}
            ws = dict(zip(active, sol.x, strict=True))
            weights = tuple(ws.get(i, Q(0)) for i in range(len(p.features)))
            if not any(weights):
                # The first data cut forces strict positivity.
                cuts.append(Cut(("positive", rows[0].name), rows[0].left, True))
                continue
        scale = weights[0] or sum(weights)
        weights = tuple(x / scale for x in weights)
        result = separate(rows, shape, weights)
        if isinstance(result, Cut):
            value = dot(result.row, weights)
            check(value < 0 or (result.strict and value == 0))
            cuts.append(result)
            continue
        check(all(dot(weights, c.row) > 0 if c.strict else dot(weights, c.row) >= 0 for c in cuts))
        verify_witness(rows, shape, weights, result)
        return {
            "status": "witness",
            "weights": dict(zip(p.features, map(str, weights), strict=True)),
            "squared": {g: [[str(x), str(y)] for x, y in knots] for g, knots in result.items()},
        }
    raise Limit("Не удалось завершить поиск index за 256 шагов")
