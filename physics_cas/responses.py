"""Rational linear responses, their minimal relations and one shared direction."""

from dataclasses import dataclass
from itertools import combinations, product
from math import comb, gcd, lcm

import sympy as sp

from .bands import ONE, ZERO, Band, Region, dot, scale, unit
from .identities import Unresolved


@dataclass(frozen=True)
class Reading:
    name: str
    source: str
    band: Band

    def accepts(self, point):
        return self.band.lo <= dot(self.band.row, point) <= self.band.hi


def circuits(readings):
    """All support-minimal dependencies, normalized to coprime integers."""
    if not readings:
        return
    n = len(readings)
    limit = min(n, len(readings[0].band.row) + 1)
    if sum(comb(n, i) for i in range(1, limit + 1)) > 10000:
        raise Unresolved("Слишком много подмножеств для поиска минимальных связей")
    for size in range(1, limit + 1):
        for group in combinations(readings, size):
            kernel = sp.Matrix([r.band.row for r in group]).T.nullspace()
            if len(kernel) != 1 or not all(kernel[0]):
                continue
            yield group, primitive(kernel[0])


def primitive(v):
    coeff = [int(x) for x in v * lcm(*(x.q for x in v))]
    divisor = gcd(*coeff) * (1 if next(x for x in coeff if x) > 0 else -1)
    return tuple(c // divisor for c in coeff)


def _basis(group):
    pivots = sp.Matrix([r.band.row for r in group]).T.rref()[1]
    return [group[i] for i in pivots]


def minors(groups):
    """Test the shared direction on every pair of common measurable forms.

    Work modulo within-source relations. Each null vector of [Aᵀ, −Bᵀ]
    describes one form measured by both sources, in different bases.
    """
    bases = [_basis(group) for group in groups.values()]
    for a, b in combinations(bases, 2):
        if min(len(a), len(b)) < 2:
            continue
        matrix = sp.Matrix([r.band.row for r in a] + [scale(r.band.row, -1) for r in b])
        for u, v in combinations(matrix.T.nullspace(), 2):
            wedge = u * v.T - v * u.T
            coeff = primitive(wedge[: len(a), len(a) :])
            yield [(x, y, c) for (x, y), c in zip(product(a, b), coeff, strict=True) if c]


def bilinear_range(terms):
    """Exact extrema over the input box, prior to imposing any model.

    Only one side needs vertex enumeration. At each vertex the expression
    is linear on the other side. Each side has at most n independent rows.
    """
    left = list(dict.fromkeys(x for x, _, _ in terms))
    right = list(dict.fromkeys(y for _, y, _ in terms))
    values = []
    for vertex in product(*[(r.band.lo, r.band.hi) for r in left]):
        point = dict(zip(left, vertex, strict=True))
        totals = dict.fromkeys(right, ZERO)
        for x, y, c in terms:
            totals[y] += c * point[x]
        values.extend(residual(right, totals.values()))
    return min(values), max(values)


def residual(group, coeff):
    lo = hi = ZERO
    for r, c in zip(group, coeff, strict=True):
        a, b = c * r.band.lo, c * r.band.hi
        lo += min(a, b)
        hi += max(a, b)
    return lo, hi


def _difference(u, v):
    return tuple(x - y for x, y in zip(u, v, strict=True))


def _perspective(n, groups, signs):
    """Variables w, t_1, ..., t_m. Physical responses are sign_i * w / t_i."""
    size = n + len(groups)
    axes = {s: unit(size, n + j) for j, s in enumerate(groups)}
    cuts = []
    for s, group in groups.items():
        for reading in group:
            b = reading.band
            row = scale(b.row, signs[s]) + (ZERO,) * len(axes)
            cuts.extend(
                [
                    (_difference(scale(axes[s], b.lo), row), ZERO),
                    (_difference(row, scale(axes[s], b.hi)), ZERO),
                ]
            )
    return size, axes, cuts


def directions(n, groups):
    """Disjunction for freely signed source strengths, including zeros.

    Sources accepting the origin can be set to zero independently. For the rest,
    simultaneous positive rescaling of (w,t) turns t_i > 0 into t_i ≥ 1.
    A global sign flip eliminates the first sign. Stop at a feasible branch.
    """
    origin = (ZERO,) * n
    active = {s: rs for s, rs in groups.items() if not all(r.accepts(origin) for r in rs)}
    if len(active) > 9:
        raise Unresolved("Слишком много источников с обязательным ненулевым откликом")
    for tail in product((1, -1), repeat=max(0, len(active) - 1)):
        signs = dict(zip(active, (1, *tail), strict=True)) if active else {}
        size, axes, cuts = _perspective(n, active, signs)
        cuts.extend((scale(axis, -ONE), -ONE) for axis in axes.values())
        region = Region(size, (), cuts=cuts)
        if region.point is None:
            yield signs, region, None
            continue
        w = region.point[:n]
        factors = {s: signs[s] / dot(axis, region.point) for s, axis in axes.items()}
        factors = {s: factors.get(s, ZERO) for s in groups}
        check_responses(groups, {s: scale(w, f) for s, f in factors.items()})
        yield signs, region, factors
        return


def linked(n, groups, ratios, target):
    """Exact projection chart for p_s = r_s p_ref, 0 < lo_s ≤ r_s ≤ hi_s.

    The reference has ratio [1,1]. Fix t_target = 1, so w = p_target.
    All other t_s = r_target / r_s are automatically bounded away from 0.
    """
    size, axes, cuts = _perspective(n, groups, dict.fromkeys(groups, 1))
    ref = axes[next(s for s, bounds in ratios.items() if bounds == (1, 1))]
    for s, axis in axes.items():
        lo, hi = ratios[s]
        cuts.append((_difference(scale(axis, lo), ref), ZERO))
        cuts.append((_difference(ref, scale(axis, hi)), ZERO))
    return Region(size, (Band(axes[target], ONE, ONE),), cuts=cuts)


def check_responses(groups, points):
    if not all(r.accepts(points[s]) for s, group in groups.items() for r in group):
        raise ArithmeticError("Подстановка в исходные полосы не прошла")


def decode(n, groups, ratios, target, point):
    """Validate each linked witness directly in the original product model."""
    t = dict(zip(groups, point[n:], strict=True))
    if t[target] != 1 or min(t.values()) <= 0:
        raise ArithmeticError("Неверная нормировка источников")
    ref = next(s for s, bounds in ratios.items() if bounds == (1, 1))
    actual = {s: t[ref] / v for s, v in t.items()}
    if not all(lo <= actual[s] <= hi for s, (lo, hi) in ratios.items()):
        raise ArithmeticError("Отношение зарядов вне заданных границ")
    base = scale(point[:n], ONE / t[ref])
    check_responses(groups, {s: scale(base, r) for s, r in actual.items()})
    return base, actual
