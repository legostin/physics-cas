"""Affine-fractional observations with positive denominators, over the reals.

The compiler only gives necessary inequalities until denominator positivity
has been proved on the inferred set. No grid of candidate coefficients.
"""

from fractions import Fraction as Q

from . import cone
from .contrast import dot
from .enclose_family import Band


def cuts(top, bottom, interval):
    """Each vector encodes its constant first, followed by its linear part."""
    for bound, sign in ((interval.lo, -1), (interval.hi, 1)):
        c, *row = (sign * (a - bound * b) for a, b in zip(top, bottom, strict=True))
        yield tuple(row), -c


def project(faces):
    """No sign assumption on the unknowns. Save dual bounds and attaining points."""
    rows, rhs = zip(*faces, strict=True)
    cols = tuple(zip(*rows, strict=True))
    n = len(cols)
    signed = cols + tuple(tuple(-x for x in col) for col in cols)
    ranges, ends, vertices = [], [], []
    for i in range(n):
        values = []
        for sign in (-1, 1):
            goal = tuple(Q(sign * (j == i)) for j in range(n))
            r = cone.maximize(signed, rhs, goal + tuple(-x for x in goal))
            item = {
                "dual": [[k, str(p)] for k, p in enumerate(r.prices) if p],
                "bound": str(r.value),
            }
            if not r.feasible:
                return {"status": "excluded", "conflict": item}
            x = tuple(a - b for a, b in zip(r.x[:n], r.x[n:], strict=True))
            values.append(sign * r.value)
            vertices.append(x)
            ends.append(item | {"point": list(map(str, x))})
        ranges.append(Band(*values))

    def valid(x):
        return all(dot(a, x) <= b for a, b in faces)

    center = tuple(r.mid for r in ranges)
    average = tuple(sum(row) / len(vertices) for row in zip(*vertices, strict=True))
    candidates = [tuple(v.limit_denominator(d) for v in center) for d in (1, 10, 100, 1000)]
    point = next(x for x in [*candidates, center, average] if valid(x))
    return {
        "status": "bounded",
        "box": [r.show() for r in ranges],
        "ends": ends,
        "point": list(map(str, point)),
    }
