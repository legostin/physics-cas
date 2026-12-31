"""A small interval contraction test for square systems.

The data are a centre residual vector, a centre Jacobian enclosure and
a Lipschitz bound for the Jacobian on a known ball. The returned ball
contains a unique root for every system satisfying the input bounds.
"""

from fractions import Fraction as Q
from math import ceil

from sympy import Matrix

from .box_jet import sqrt_hi
from .casimir_shells import check
from .vacuum_series import Box


def norm(values, digits=30):
    return sqrt_hi(
        sum((q.absolute().hi if isinstance(q, Box) else abs(q)) ** 2 for q in values),
        grid=10**digits,
    )


def flat(m):
    return [v for row in m for v in row]


def mid(q, grid=10**25):
    return Q(round(Q(q.lo + q.hi, 2) * grid), grid)


def ceiling(x, n):
    return Q(ceil(10**n * x), 10**n)


def enclose(values, jacobian, speed, domain, *, entries=()):
    n = len(values)
    check(0 < n <= 32 and len(jacobian) == n and all(len(line) == n for line in jacobian))
    check(
        all(
            isinstance(v, Box) and isinstance(v.lo, (int, Q)) and isinstance(v.hi, (int, Q))
            for v in [*values, *flat(jacobian)]
        )
    )
    check(
        isinstance(speed, (int, Q)) and speed >= 0 and isinstance(domain, (int, Q)) and domain > 0
    )
    seed = [[mid(c) for c in row] for row in jacobian]
    J = Matrix(seed)
    check(J.det() != 0, "Вырожденная центральная матрица")
    inverse = [[Q(t) for t in row] for row in J.inv().tolist()]
    # The exact inverse of the rounded matrix is used only to bound its norm.
    bound = ceiling(norm(flat(inverse)), 4)
    # Do not let a common absolute grid swamp a tiny residual that
    # will be multiplied by a large inverse. Round only outwards.
    precision = max(26, 20 + len(str(ceil(bound))))
    residual = ceiling(norm(values, precision + 4), precision)
    error = ceiling(
        norm(
            (t - Box(q, q) for t, q in zip(flat(jacobian), flat(seed), strict=True)), precision + 4
        ),
        precision,
    )
    radius = ceiling(2 * bound * residual, 24) or min(Q(1, 10**22), domain)
    factor = ceiling(bound * (error + speed * radius), 14)
    check(
        radius <= domain and factor < 1 and bound * residual + radius * factor < radius,
        "Не удалось доказать сжатие в заданной области",
    )
    responses = []
    for i, j in entries:
        check(type(i) is int and type(j) is int and 0 <= i < n and 0 <= j < n)
        a = ceiling(norm(inverse[i]), 10)
        b = ceiling(norm(row[j] for row in inverse), 10)
        # J* is the true Jacobian at the root, A the nominal inverse.
        # J*⁻¹ - A = -A (J* - J) J*⁻¹. For the rightmost factor only
        # the norm of its j-th column is needed.
        delta = ceiling(a * b * (error + speed * radius) / (1 - factor), 16)
        upper = ceiling(inverse[i][j], 16)
        lo = upper - Q(1, 10**16) - delta
        responses.append(
            {
                "index": [i, j],
                "row_norm": str(a),
                "column_norm": str(b),
                "radius": str(delta),
                "entry": [str(lo), str(upper + delta)],
            }
        )
    return {
        "dimension": n,
        "inverse_bound": str(bound),
        "residual": str(residual),
        "derivative_error": str(error),
        "speed": str(speed),
        "radius": str(radius),
        "domain": str(domain),
        "contraction": str(factor),
        "responses": responses,
    }
