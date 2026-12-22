"""Construct an exact alternative with an intermediate field."""

from fractions import Fraction as Q
from math import isqrt

import sympy as sp

from .passive_models import Candidate, check


def companion(k, damping):
    n = len(k)
    eye = sp.eye(n)
    mat = sp.Matrix(k).row_join(-damping * eye).col_join(eye.row_join(sp.zeros(n)))
    return tuple(tuple(map(Q, row)) for row in mat.tolist())


def encode(rows):
    return [list(map(str, row)) for row in rows]


def extend(source, name):
    m = source.transition
    check(len(m) == 4, "Для lift нужна матрица 4×4")
    k = tuple(row[:2] for row in m[:2])
    (a, b), (c, d) = k
    beta = -m[0][2]
    check(b * c != 0 and m == companion(k, beta), "Для lift нужна связанная пара второго порядка")
    r = s = Q(1)
    # For a reciprocal pair with rational eigenvalues choose r,s on the
    # upper eigendirection. This makes both links through Z reciprocal.
    discr = (a - d) ** 2 + 4 * b * c
    root = Q(isqrt(discr.numerator), isqrt(discr.denominator)) if discr >= 0 else None
    if b == c and root**2 == discr:
        lam = (a + d + root) / 2
        r = (lam - d) / b
        z = lam - b / (r * s)
    else:
        # Pick the extra spatial eigenvalue to be zero.
        z = b + c
    p, q = b / s, c / r
    ext = (
        (a - p * r, Q(0), p),
        (Q(0), d - q * s, q),
        (r * a + s * c - z * r, r * b + s * d - z * s, z),
    )
    extra = z - p * r - q * s
    hidden = companion(ext, beta)
    block = sp.Matrix([[1, 0], [0, 1], [r, s]])
    T = sp.diag(block, block)
    check(sp.Matrix(hidden) * T == T * sp.Matrix(m))
    sensors = {}
    for label, (delay, row) in source.sensors.items():
        w = (*row[:2], Q(0), *row[2:], Q(0))
        check(sp.Matrix([w]) * T == sp.Matrix([row]))
        sensors[label] = (delay, w)
    bound = source.limit * max(1, abs(r) + abs(s))
    model = Candidate(name, hidden, sensors, bound, Q(0), Q(0))
    record = {
        "source": source.name,
        "target": name,
        "embedding": encode(T.tolist()),
        "transition": encode(hidden),
        "sensors": {c: [lag, list(map(str, w))] for c, (lag, w) in sensors.items()},
        "limit": str(bound),
        "symmetric": sp.Matrix(ext) == sp.Matrix(ext).T,
        "extra_pair": [str(extra), str(beta)],
    }
    return model, record


def expand(spec, p):
    if "lift" not in spec:
        return None, p
    from dataclasses import replace

    from .expressions import symbols

    pair = spec["lift"]
    check(isinstance(pair, list) and len(pair) == 2)
    base, name = pair
    sources = {item.name: item for item in p.models}
    symbols([*sources, name])
    check(base in sources and len(p.models) < 12)
    extra, info = extend(sources[base], name)
    return info, replace(p, models=(*p.models, extra))
