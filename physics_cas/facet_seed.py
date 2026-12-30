"""Propose relative squared radii. Only integer shapes reach the certifier.

This numerical step can fail to find the optimum. The reported bounds are
computed independently and hold for any proposed positive shape.
"""

from collections import Counter
from functools import lru_cache
from math import ceil, exp, gcd, isfinite, log, pi, prod, sqrt


def moments(t):
    """Theta, mean of t*j² and its variance, using Poisson reflection."""
    if t < pi:
        z, m, v = moments((pi * pi) / t)
        return sqrt(pi / t) * z, 0.5 - m, 0.5 - 2 * m + v
    if t > 100:
        return 1.0, 0.0, 0.0
    a = b = 0.0
    z = 1.0
    for j in range(1, 7):
        q = t * j * j
        w = 2 * exp(-q)
        z += w
        a += q * w
        b += q * q * w
        if q > 60:
            break
    return z, a / z, b / z - (a / z) ** 2


def jacobian(b, groups, p):
    """Derivatives of log gradients relative to the first price class."""
    count = len(b)
    a = [exp(y) for y in b]
    u = p / 2
    first = [0.0] * count
    second = [[0.0] * count for _ in b]
    # Integrate in log proper time. Overall factors cancel in the equations.
    low = -ceil(8 * (max(b) + 39 / (u - sum(groups) / 2)))
    high = ceil(8 * log(u + 90))
    for k in range(low, high + 1):
        t = exp(k / 8)
        data = [moments(t * q) for q in a]
        common = t**u * prod(v[0] ** g for v, g in zip(data, groups, strict=True))
        for i, (_, x, var) in enumerate(data):
            first[i] += common * x
            second[i][i] += common * var
            for j, (_, y, _) in enumerate(data):
                second[i][j] += common * x * groups[j] * y
    lg = [log(x) + u * y for x, y in zip(first, b, strict=True)]
    jac = [
        [((u + 1) if i == j else 0) - second[i][j] / first[i] for j in range(count)]
        for i in range(count)
    ]
    return lg, jac


def solve(matrix):
    n = len(matrix)
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(matrix[i][j]))
        matrix[j], matrix[k] = matrix[k], matrix[j]
        if abs(matrix[j][j]) < 1e-14:
            return None
        row = [x / matrix[j][j] for x in matrix[j]]
        for i in range(n):
            if i != j:
                a = matrix[i][j]
                matrix[i] = [x - a * y for x, y in zip(matrix[i], row, strict=True)]
        matrix[j] = row
    return [x[-1] for x in matrix]


@lru_cache(maxsize=128)
def propose(prices, p, grid):
    """Damped Newton on distinct prices, rounded to a rational witness."""
    d = len(prices)
    counts = Counter(prices)
    if len(counts) == 1:
        return (1,) * d
    classes = sorted(counts)
    groups = [counts[a] for a in classes]
    goal = [log(q.numerator) - log(q.denominator) for q in classes]
    b = [0.0] * len(goal)
    best = b
    error = float("inf")
    for _ in range(26):
        lg, jac = jacobian(b, groups, p)
        delta = [y - x for x, y in zip(lg, goal, strict=True)]
        loss = max(delta) - min(delta)
        if loss < error:
            best, error = b, loss
        if error < 1e-11:
            break
        matrix = [
            [x - y for x, y in zip(row[1:], jac[0][1:], strict=True)] + [v - delta[0]]
            for v, row in zip(delta[1:], jac[1:], strict=True)
        ]
        step = solve(matrix)
        if step is None or not all(isfinite(x) for x in step):
            break
        shrink = max(1.0, max(map(abs, step)) / log(4))
        nxt = [0.0]
        for x, y in zip(b[1:], step, strict=True):
            nxt.append(min(log(64), max(nxt[-1], x + y / shrink)))
        if nxt == b:
            break
        b = nxt
    shape = [round(grid * exp(y)) for y in best]
    g = gcd(*shape)
    index = {q: shape[i] // g for i, q in enumerate(classes)}
    return tuple(index[x] for x in prices)
