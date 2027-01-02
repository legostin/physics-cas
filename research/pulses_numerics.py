"""Numerical controls for the smooth plateau of study 117.

Integrate individual rays with RK4, retaining both columns of each transfer.
The pure solutions and the amplitude bound are proved independently in Lean.
"""

from functools import lru_cache
from math import tanh

from physics_cas.pulses import check


def transition(t):
    if t <= 0:
        return 0.0
    if t >= 1:
        return 1.0
    return (1 + tanh((1 / (1 - t) - 1 / t) / 2)) / 2


def bump(t):
    return transition(4 * t) * transition(4 * (1 - t))


@lru_cache(maxsize=10)
def grid(n):
    return tuple(bump(i / (2 * n)) ** 2 for i in range(2 * n + 1))


def propagate(n, z, x, v, path=None):
    """Along one axis, also integrate twice the v increment for a null ray."""
    h = 1 / n
    d = h / 2
    points = grid(n)
    clock = 0.0
    for i in range(n):
        p = z * points[2 * i]
        m = z * points[2 * i + 1]
        q = z * points[2 * i + 2]
        x2, u2 = x + d * v, v - d * p * x
        x3, u3 = x + d * u2, v - d * m * x2
        x4, u4 = x + h * u3, v - h * m * x3
        if path is not None:
            clock += (
                h
                / 6
                * (
                    v * v
                    - p * x * x
                    + 2 * (u2 * u2 + u3 * u3 - m * (x2 * x2 + x3 * x3))
                    + u4 * u4
                    - q * x4 * x4
                )
            )
        x, v = (
            x + h / 6 * (v + 2 * u2 + 2 * u3 + u4),
            v - h / 6 * (p * x + 2 * m * (x2 + x3) + q * x4),
        )
        if path is not None:
            path.append((x, v))
    return x, v, clock


def matrix(n, z):
    a, c, _ = propagate(n, z, 1.0, 0.0)
    b, d, _ = propagate(n, z, 0.0, 1.0)
    return a, b, c, d


def mul(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def trace(n, r, z):
    m = mul(matrix(n, r * z), matrix(n, z))
    return m[0] + m[3]


def tune(n, r):
    """Take the first observed positive-to-negative crossing on a coarse grid."""
    b = next(j / 4 for j in range(1, 193) if trace(n, r, j / 4) <= 0)
    a = b - 0.25
    for _ in range(44):
        t = (a + b) / 2
        if trace(n, r, t) > 0:
            a = t
        else:
            b = t
    return (a + b) / 2


def ray(n, r, z, x, v, swap=False):
    path = [(x, v)]
    value = 0.0
    strengths = (r * z, z) if swap else (z, r * z)
    for g in strengths * 2:
        x, v, clock = propagate(n, g, x, v, path)
        value += clock
    return path, value


def residual(n, r, z):
    a = matrix(n, z)
    b = matrix(n, r * z)
    errors = []
    for m in (a, b):
        errors.append(abs(m[0] * m[3] - m[1] * m[2] - 1))
    for swap, block in enumerate((mul(b, a), mul(a, b))):
        errors.extend(abs(x - y) for x, y in zip(mul(block, block), (-1, 0, 0, -1), strict=True))
        for x, v in ((1.0, 0.0), (0.0, 1.0), (0.7, -0.35)):
            path, d = ray(n, r, z, x, v, swap)
            y, w = path[-1]
            errors.extend((abs(x + y), abs(v + w), abs(d)))
    return max(errors)


def control():
    results = []
    for r in (-1, -0.5, 0, 0.5, 1):
        z = tune(512, r)
        finer = tune(1024, r)
        err = residual(2048, r, finer)
        check(0 < finer <= 48 and abs(z - finer) < 1e-8 and err < 1e-8)
        results.append(
            {
                "r": str(r),
                "scale": f"{finer:.9f}",
                "scale_change_below": "1e-8",
                "residual_below": "1e-8",
                "ricci_at_center": f"{finer * (1 + r):.9f}",
            }
        )
    return {
        "tuning_meshes": [512, 1024],
        "check_mesh": 2048,
        "rows": results,
        "scope": "Numerical roots on a sampled branch. Existence in (0,48] is exact. Uniqueness is not asserted.",
    }
