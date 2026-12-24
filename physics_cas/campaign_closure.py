"""Cross-checks on raw readings in a row. Only their scalar projection is used."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product
from math import prod

import sympy as sp

from .bands import Band
from .contrast import dot
from .design import Span
from .latent_fit import strings
from .latent_lp import linear, negate
from .latent_models import band, check, vector
from .polytope import axis_bands, vertices


@dataclass(frozen=True)
class Section:
    indices: tuple
    points: tuple
    rows: tuple
    conflict: dict | None

    def report(self):
        return {
            "conflict": self.conflict,
            "indices": list(self.indices),
            "vertices": list(map(strings, self.points)),
        }

    def segments(self):
        if not self.points:
            return []
        # All projections onto one dimension are intervals. The segments
        # from a common vertex reach both extrema without triangulation.
        return [(self.points[0], v) for v in self.points[1:] or self.points]


def sections(source, holes, raw):
    check(isinstance(raw, dict))
    if not raw:
        return {}
    check(holes is not None)
    by_name = {r.name: r for r in source.rows}
    check(raw.keys() <= by_name.keys())
    result = {}
    for name, tests in sorted(raw.items()):
        row = by_name[name]
        check(isinstance(tests, list) and 1 <= len(tests) <= 8)
        bands = []
        for test in tests:
            check(isinstance(test, list) and len(test) == 2)
            a = vector(test[0], len(row.values))
            check(
                any(a) and (name not in holes or not a[holes[name][0]]),
                "Сверка должна использовать только известные отсчёты",
            )
            v, e = band(test[1])
            bands.append((a, v - e, v + e))
        idx = tuple(i for i in range(len(row.values)) if any(a[i] for a, _, _ in bands))
        check(len(idx) <= 6, "В одной строке сверьте не более шести исходных чисел")
        cuts = [
            Band(tuple(sp.Rational(a[i]) for i in idx), sp.Rational(lo), sp.Rational(hi))
            for a, lo, hi in bands
        ]
        box = [
            Span(sp.Rational(v - e), sp.Rational(v + e)) for v, e in (row.values[i] for i in idx)
        ]
        points = tuple(tuple(map(Q, p)) for p in vertices(box, cuts))
        rows = []
        for b in axis_bands(box) + cuts:
            u = tuple(map(Q, b.row))
            rows.extend([(u, Q(b.hi)), (negate(u), -Q(b.lo))])
        conflict = None
        if not points:
            conflict = linear(rows, (Q(0),) * len(idx))["conflict"]
        result[name] = Section(idx, points, tuple(rows), conflict)
    check(
        prod(max(1, len(s.points) - 1) for s in result.values()) <= 32,
        "Слишком много сочетаний проверочных отрезков",
    )
    return result


def variants(p):
    for edges in product(*(v.segments() for v in p.sections.values())):
        choice = dict(zip(p.sections, edges, strict=True))
        rows = []
        changes = {}
        for row in p.source.rows:
            if row.name not in choice:
                rows.append(row)
                continue
            a, b = choice[row.name]
            delta = [Q(0)] * len(row.values)
            readings = list(row.values)
            for i, x, y in zip(p.sections[row.name].indices, a, b, strict=True):
                readings[i] = ((x + y) / 2, Q(0))
                delta[i] = (y - x) / 2
            direction = tuple(dot(delta, col) for col in zip(*row.frame, strict=True))
            changes[row.name] = delta
            rows.append(
                replace(
                    row, frame=row.frame + (direction,), values=tuple(readings) + ((Q(0), Q(1)),)
                )
            )
        q = replace(p.source, rows=tuple(rows))
        yield replace(p, source=q), changes


def restore(model, changes):
    for name, delta in changes.items():
        raw = model["rows"][name]["readings"]
        t = Q(raw.pop())
        raw[:] = strings(Q(a) + t * b for a, b in zip(raw, delta, strict=True))
