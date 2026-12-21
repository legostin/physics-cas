"""Bounded rational polytopes and projections of affine response bands."""

from dataclasses import dataclass
from itertools import combinations, pairwise, product
from math import comb, lcm

import sympy as sp

from .bands import Band, dot, unit
from .design import Span


@dataclass(frozen=True)
class Signal:
    center: object
    row: tuple
    error: object

    def value(self, x):
        return self.center + dot(self.row, x)

    def restrict(self, reading, tolerance, inner):
        radius = tolerance - self.error if inner else tolerance + self.error
        if radius < 0:
            return None
        mid = reading - self.center
        return Band(self.row, mid - radius, mid + radius)

    def report(self):
        return [str(self.center), list(map(str, self.row)), str(self.error)]


def axis_bands(domain):
    return [Band(unit(len(domain), j), value.lo, value.hi) for j, value in enumerate(domain)]


def integer_band(band):
    scale = lcm(*(int(v.q) for v in (*band.row, band.lo, band.hi)))
    return (tuple(int(v * scale) for v in band.row), int(band.lo * scale), int(band.hi * scale))


def determinant(rows):
    if not rows:
        return 1
    if len(rows) == 1:
        return rows[0][0]
    if len(rows) == 2:
        return rows[0][0] * rows[1][1] - rows[0][1] * rows[1][0]
    return sum(
        (-1) ** i * v * determinant(tuple(r[:i] + r[i + 1 :] for r in rows[1:]))
        for i, v in enumerate(rows[0])
        if v
    )


def vertices(domain, constraints):
    """All extreme points, including those of lower-dimensional intersections.

    The explicit box makes the intersection compact. At each vertex there are n
    independent active normals. Work with integer determinants until the last step.
    """
    n = len(domain)
    relevant = []
    for b in constraints:
        if b is None:
            return ()
        low = high = sp.S.Zero
        for c, d in zip(b.row, domain, strict=True):
            a, t = c * d.lo, c * d.hi
            low += min(a, t)
            high += max(a, t)
        if low > b.hi or high < b.lo:
            return ()
        if b.lo > low or b.hi < high:
            relevant.append(b)
    if not relevant:
        return tuple(product(*(sorted({s.lo, s.hi}) for s in domain)))
    rows = [integer_band(b) for b in axis_bands(domain) + relevant]
    if comb(len(rows), n) * 2**n > 100000:
        raise ValueError("Слишком много граней для полного перебора вершин")
    answers = set()
    for chosen in combinations(rows, n):
        matrix = tuple(r[0] for r in chosen)
        det = determinant(matrix)
        if not det:
            continue
        sign = 1 if det > 0 else -1
        det = abs(det)
        inverse = []
        for j in range(n):
            inverse.append(
                tuple(
                    sign
                    * (-1) ** (i + j)
                    * determinant(
                        tuple(row[:j] + row[j + 1 :] for row in matrix[:i] + matrix[i + 1 :])
                    )
                    for i in range(n)
                )
            )
        for rhs in product(*(sorted({lo, hi}) for _, lo, hi in chosen)):
            nums = tuple(sum(a * b for a, b in zip(row, rhs, strict=True)) for row in inverse)
            if all(
                lo * det <= sum(a * b for a, b in zip(row, nums, strict=True)) <= hi * det
                for row, lo, hi in rows
            ):
                answers.add(tuple(sp.Rational(num, det) for num in nums))
    return tuple(sorted(answers))


def extent(values):
    values = tuple(values)
    return Span(min(values), max(values))


def union(spans):
    intervals = []
    for v in sorted(spans, key=lambda v: v.lo):
        if intervals and v.lo <= intervals[-1].hi:
            intervals[-1] = Span(intervals[-1].lo, max(v.hi, intervals[-1].hi))
        else:
            intervals.append(v)
    return intervals


def chains(points):
    """Lower and upper monotone chains in the (reading, target) plane."""
    ordered = sorted(set(points))

    def walk(seq):
        chain = []
        for p in seq:
            while len(chain) >= 2:
                a, b = chain[-2:]
                if (b[0] - a[0]) * (p[1] - a[1]) > (b[1] - a[1]) * (p[0] - a[0]):
                    break
                chain.pop()
            chain.append(p)
        return chain

    return walk(ordered), list(reversed(walk(reversed(ordered))))


def support_slope(points):
    """Direction of a narrowest strip x-k*y for the whole projected convex hull."""
    hull = chains(points)
    candidates = {sp.S.Zero}
    points = set()
    for chain in hull:
        points.update(chain)
        for p, q in pairwise(chain):
            if p[0] != q[0]:
                candidates.add((p[1] - q[1]) / (p[0] - q[0]))

    def score(k):
        interval = extent(x - k * y for y, x in points)
        return interval.hi - interval.lo, abs(k), k

    return min(candidates, key=score)


def widest(polygons):
    """Maximum vertical section of a finite union, with two realizing points.

    A point is (reading, target, cell index, full coordinates). Between consecutive
    vertex abscissas, every pair of active boundary segments has affine difference.
    Closed support includes all vertical edges, isolated vertices and contact ties.
    """
    levels = {}
    segments = []

    def include(p):
        y = p[0]
        if y not in levels:
            levels[y] = (p, p)
        else:
            a, b = levels[y]
            levels[y] = min(a, p), max(b, p)

    for polygon in polygons:
        for chain in chains(polygon):
            for p in chain:
                include(p)
            segments.extend((a, b) for a, b in pairwise(chain) if b[0] > a[0])
    if not levels:
        return None
    from bisect import bisect_left, bisect_right

    values = sorted(levels)
    for a, b in segments:
        for y in values[bisect_right(values, a[0]) : bisect_left(values, b[0])]:
            t = (y - a[0]) / (b[0] - a[0])
            x = a[1] + t * (b[1] - a[1])
            lo, hi = levels[y]
            if x < lo[1] or x > hi[1]:
                include(
                    (y, x, a[2], tuple(i + t * (j - i) for i, j in zip(a[3], b[3], strict=True)))
                )
    a, b = max(levels.values(), key=lambda v: v[1][1] - v[0][1])
    return b[1] - a[1], a, b
