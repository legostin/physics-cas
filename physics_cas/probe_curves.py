"""Exact outer and attained inner bounds for a normalized decreasing convex curve.

A hinge at h>0 has response max(0,1-z/h). We reserve h=0 for the
constant 1. No lattice of hinge locations is assumed in a certificate.
"""

import itertools
from fractions import Fraction as Q

from .cone import maximize
from .contrast import Limit
from .probe_poles import _pack
from .synthesis import vector


def atom(h, z, mean=False):
    if h == 0 or z == 0:
        return Q(1)
    if mean:
        return h / (2 * z) if h <= z else 1 - z / (2 * h)
    return max(Q(0), 1 - z / h)


def _problem(rows, knots):
    # The two signed columns of each nuisance have combined weight <= 1.
    width = len(rows[0].bias)
    bounds = [Q(1), Q(-1)]
    for r in rows:
        bounds.extend([r.hi, -r.lo])
    bounds.extend([Q(1)] * width)
    cols = []
    for h in knots:
        col = [Q(1), Q(-1)]
        for r in rows:
            v = r.probe.left[0] * r.probe.right[0] * atom(h, r.probe.z)
            col.extend([v, -v])
        cols.append(col + [Q(0)] * width)
    for j in range(width):
        for sign in (1, -1):
            col = [Q(0), Q(0)]
            for r in rows:
                v = sign * r.bias[j]
                col.extend([v, -v])
            cols.append(col + [Q(int(i == j)) for i in range(width)])
    return cols, bounds


def _minimum(a, b, c, l, r):
    candidates = [l, r]
    if a > 0 and l < -b / (2 * a) < r:
        candidates.append(-b / (2 * a))
    return min(((a * h + b) * h + c, h) for h in candidates)


def _test(prices, rows, breaks, z, mean, sign, pad):
    """Multiply dual slack by h, then check all segments including boundary values."""
    costs = {}
    for i, r in enumerate(rows):
        k = r.probe.z
        costs[k] = (
            costs.get(k, Q(0))
            + (prices[2 * i + 2] - prices[2 * i + 3]) * r.probe.left[0] * r.probe.right[0]
        )
    if not mean:
        costs[z] = costs.get(z, Q(0)) - sign
    base = prices[0] - prices[1] + pad
    pieces = []
    worst = (Q(0), None)
    for left, right in itertools.pairwise(breaks):
        a, b, c = Q(0), base, Q(0)
        for k, v in costs.items():
            if k <= left:
                b += v
                c -= k * v
        if mean:
            if right <= z:
                a -= sign / (2 * z)
            else:
                b -= sign
                c += sign * z / 2
        minimum, h = _minimum(a, b, c, left, right)
        if minimum < worst[0]:
            worst = (minimum, h)
        pieces.append((left, right, a, b, c))
    constant = base + sum(costs.values()) - (sign if mean else 0)
    if constant < 0:
        raise ArithmeticError("Нарушена оценка для постоянной")
    return worst[1], pieces, constant


def _solve(rows, z, mean, sign, eps, proof):
    breaks = sorted({Q(0), z, *(r.probe.z for r in rows)})
    knots = breaks.copy()
    for _ in range(80):
        columns, bounds = _problem(rows, knots)
        obj = [sign * atom(h, z, mean) for h in knots] + [Q(0)] * (len(columns) - len(knots))
        result = maximize(columns, bounds, obj)
        if not result.feasible:
            # Training uses point values only. Interpolation between adjacent
            # training knots is a convex combination in the variable 1/h.
            proof.infeasible(columns, bounds, result.prices)
            return {"status": "EXCLUDED", "knots": vector(knots), "weights": _pack(result.prices)}
        for pad in (Q(0), eps):
            h, pieces, const = _test(result.prices, rows, breaks, z, mean, sign, pad)
            if h is None:
                break
        if h is not None:
            if h in knots or h <= 0:
                raise ArithmeticError("Повтор узла при разделении")
            # Avoid denominator growth under repeated quadratic minimization.
            approx = h.limit_denominator(10**7)
            if approx not in knots and 0 < approx <= breaks[-1]:
                piece = next(p for p in pieces if p[0] <= approx <= p[1])
                _, _, a, b, c = piece
                if (a * approx + b) * approx + c < 0:
                    h = approx
            knots.append(h)
            continue
        outer = result.value + pad
        proof.curve(rows, z, mean, sign, pieces, const, pad, result.prices, outer)
        bias = [
            a - b
            for a, b in zip(result.x[len(knots) :: 2], result.x[len(knots) + 1 :: 2], strict=True)
        ]
        model = [vector([k, p]) for k, p in zip(knots, result.x[: len(knots)], strict=True) if p]
        return {
            "outer": str(sign * outer),
            "attained": str(sign * result.value),
            "weights": _pack(result.prices),
            "pad": str(pad),
            "hinges": model,
            "bias": vector(bias),
            "segments": [vector(p) for p in pieces],
            "constant": str(const),
        }
    raise Limit("Не достигнут допуск для выпуклых кривых")


def compare(rows, queries, eps, proof):
    tests = []
    best = None
    for i, q in enumerate(queries):
        result = {"z": str(q.z)}
        for k, mean in (("direct", False), ("average", True)):
            result[k] = {}
            for side, sign in (("low", -1), ("high", 1)):
                edge = _solve(rows, q.z, mean, sign, eps, proof)
                if edge.get("status") == "EXCLUDED":
                    return edge
                result[k][side] = edge
        gap = Q(result["average"]["low"]["outer"]) - Q(result["direct"]["high"]["outer"])
        result["gap"] = str(gap)
        if gap > 0 and (best is None or gap > best[0]):
            best = gap, i
        tests.append(result)
    choice = None if best is None else {"index": best[1], "error_below": str(best[0] / 2)}
    return {"status": "BRACKETED", "tests": tests, "separation": choice}
