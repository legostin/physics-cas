"""Separation oracle for arbitrary continuous nondecreasing concave profiles."""

import itertools
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q

from .profile_models import check


def hull(nodes, shape):
    """Piecewise-linear least concave majorant, followed by a flat tail.

    Each node is (position, lower bound, row index). In rising mode we
    also insert the upper check positions to allow a delayed increase.
    """
    result = [(Q(0), Q(0), -1)]
    if shape == "zero":
        return result
    for x, y, i in sorted(nodes, key=lambda v: (v[0], -v[1], v[2])):
        if x == result[-1][0] or y <= result[-1][1]:
            continue
        if shape != "rising":
            while len(result) > 1:
                a, b, _ = result[-2]
                c, d, _ = result[-1]
                if (d - b) * (x - c) > (y - d) * (c - a):
                    break
                result.pop()
        result.append((x, y, i))
    return result


def mix(a, b, x):
    check(a < x < b, "Вне хорды")
    return (b - x) / (b - a)


def locate(points, xs, x, rising):
    k = bisect_right(xs, x) - 1
    a, b, j = points[k]
    if x == a or rising or k + 1 == len(points):
        return b, (j,)
    c, d, l = points[k + 1]
    t = mix(a, c, x)
    return t * b + (1 - t) * d, (j, l)


def knots(problem, point):
    lo, hi = problem.values(point)
    nodes = [(r, v, i) for i, (r, v) in enumerate(zip(problem.right, lo, strict=True))]
    if problem.shape == "linear":
        x = max(problem.right)
        m = max(Q(0), *(v / u for u, v, _ in nodes))
        return [(Q(0), Q(0)), (x, m * x)], lo, hi
    curve = hull(nodes, problem.shape)
    xs = [x for x, _, _ in curve]
    rising = problem.shape == "rising"
    if rising:
        # Prefix maximum only at the finitely many constrained locations.
        # A step function itself would not be an admissible continuous field.
        curve = [
            (x, locate(curve, xs, x, True)[0], -1)
            for x in sorted({*xs, *problem.left, *problem.right})
        ]
    return [(x, y) for x, y, _ in curve], lo, hi


def violations(problem, point):
    lo, hi = problem.values(point)
    for i, (l, h) in enumerate(zip(lo, hi, strict=True)):
        if l > h:
            yield l - h, ("span", i)
    if problem.shape == "zero":
        for i, (l, h) in enumerate(zip(lo, hi, strict=True)):
            if l > 0:
                yield l, ("zero", i)
            if h < 0:
                yield -h, ("line", i, -1)
        return
    if problem.shape == "linear":
        slope, j = max((l / x, i) for i, (l, x) in enumerate(zip(lo, problem.right, strict=True)))
        for i, (x, h) in enumerate(zip(problem.left, hi, strict=True)):
            if max(Q(0), slope) * x > h:
                yield max(Q(0), slope) * x - h, ("ray", i, j) if slope > 0 else ("line", i, -1)
        return
    curve = hull(
        [(x, l, i) for i, (x, l) in enumerate(zip(problem.right, lo, strict=True))], problem.shape
    )
    xs = [x for x, _, _ in curve]
    for i, (x, h) in enumerate(zip(problem.left, hi, strict=True)):
        v, indices = locate(curve, xs, x, problem.shape == "rising")
        if v > h:
            yield v - h, ("line", i, *indices)


def value(curve, x):
    xs = [a for a, _ in curve]
    k = bisect_right(xs, x) - 1
    a, b = curve[k]
    if a == x or k + 1 == len(curve):
        return b
    c, d = curve[k + 1]
    return b + (d - b) * (x - a) / (c - a)


def witness(problem, point):
    """Numerically independent check of an interpolant at both ends of every box."""
    curve, lo, hi = knots(problem, point)
    check(curve[0] == (0, 0))
    previous = None
    for (a, b), (c, d) in itertools.pairwise(curve):
        check(c > a and d >= b)
        slope = (d - b) / (c - a)
        if problem.shape != "rising":
            check(previous is None or previous >= slope)
        previous = slope
    if problem.shape == "zero":
        check(len(curve) == 1)
    xs = [x for x, _ in curve]
    ys = [y for _, y in curve]
    positions = []
    for a, b, l, h in zip(problem.left, problem.right, lo, hi, strict=True):
        v = value(curve, a)
        check(v <= h and value(curve, b) >= l and l <= h, "Профиль не пересекает прямоугольник")
        if v >= l:
            x = a
        else:
            j = bisect_left(ys, l)
            x = xs[j - 1] + (l - ys[j - 1]) * (xs[j] - xs[j - 1]) / (ys[j] - ys[j - 1])
        check(a <= x <= b and l <= value(curve, x) <= h)
        positions.append(str(x))
    return {"knots": [[str(x), str(y)] for x, y in curve], "positions": positions}
