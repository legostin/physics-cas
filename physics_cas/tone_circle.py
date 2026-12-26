"""Enclose the minimum of a maximum of affine supports over a whole circle."""

from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heappop, heappush
from math import gcd

from .levels_models import number


def check(condition, reason="Проверьте постановку задачи tone"):
    if not condition:
        raise ValueError(reason)


def rotate(x, y, quarter):
    for _ in range(quarter):
        x, y = -y, x
    return x, y


def direction(j, a, b=None):
    """Homogeneous coordinates of the circle point, or its polar blossom."""
    if b is None:
        b = a
    u, d = a.numerator, a.denominator
    v, f = b.numerator, b.denominator
    return (*rotate(d * f - u * v, u * f + v * d, j), d * f + u * v)


@dataclass(frozen=True, order=True)
class Cut:
    c: int
    s: int
    h: int
    delta: int

    def __post_init__(self):
        check(self.h > 0 and self.delta >= 0)

    @classmethod
    def normalized(cls, c, s, h, delta):
        values = c, s, h, delta
        k = max(1, gcd(*values))
        return cls(*(x // k for x in values))

    @classmethod
    def read(cls, row):
        check(isinstance(row, list) and len(row) == 4)
        v = [number(x) for x in row]
        check(all(x.denominator == 1 for x in v))
        return cls.normalized(*map(int, v))

    def values(self):
        return [str(x) for x in (self.c, self.s, self.h, self.delta)]

    def at(self, point, sign):
        x, y, z = point
        return Q(self.c * x + self.s * y - sign * self.delta * z, self.h * z)


def envelope(rows, sign, precision=14, limit=2048):
    """Outer (+) or inner (-) threshold for the rows of a compressed problem.

    On each rational quarter-arc the three homogeneous Bernstein coefficients
    give a rigorous lower bound for the reciprocal amplitude required there.
    """
    check(sign in (-1, 1))
    queue = []
    sampled = {}
    best = None
    point = None

    def sample(j, t):
        nonlocal best, point
        if (j, t) not in sampled:
            xy = direction(j, t)
            cuts = tuple(c.at(xy, sign) for c in rows)
            top = max((Q(0), *cuts))
            if best is None or top < best:
                best, point = top, (j, t)
            sampled[j, t] = cuts
        return sampled[j, t]

    def push(j, a, b):
        lo, hi = sample(j, a), sample(j, b)
        mid = direction(j, a, b)
        active = -1
        low = Q(0)
        for i, cut in enumerate(rows):
            if lo[i] > low and hi[i] > low:
                value = min(lo[i], hi[i], cut.at(mid, sign))
                if value > low:
                    active, low = i, value
        heappush(queue, (low, j, a, b, active))

    for j in range(4):
        push(j, Q(0), Q(1))
    while len(queue) < limit and queue[0][0] * (2**precision + 1) < best * 2**precision:
        if queue[0][2].denominator.bit_length() > 128:
            break
        _, j, a, b, _ = heappop(queue)
        m = (a + b) / 2
        push(j, a, m)
        push(j, m, b)
    low = queue[0][0]
    check(0 <= low <= best)
    j, t = point
    x, y, z = direction(j, t)
    return {
        "reciprocal": [str(low), str(best)],
        "upper": str(1 / low) if low else None,
        "witness": {
            "amplitude": str(1 / best) if best else None,
            "quadrant": j,
            "t": str(t),
            "cos": str(Q(x, z)),
            "sin": str(Q(y, z)),
        },
        "converged": low * (2**precision + 1) >= best * 2**precision,
        "cover": [[j, str(a), str(b), i] for _, j, a, b, i in sorted(queue, key=lambda x: x[1:])],
    }


def audit_envelope(rows, sign, result):
    lo, hi = map(Q, result["reciprocal"])
    w = result["witness"]
    x, y = Q(w["cos"]), Q(w["sin"])
    check(lo >= 0 and hi >= lo and x * x + y * y == 1)
    check(all(c.c * x + c.s * y <= c.h * hi + sign * c.delta for c in rows))
    j, start = 0, Q(0)
    for k, left, right, i in result["cover"]:
        a, b = Q(left), Q(right)
        check(j == k and a == start and a < b <= 1)
        start = b
        if start == 1:
            j += 1
            start = Q(0)
        if lo:
            check(0 <= i < len(rows))
            c = rows[i]
            # Recompute all three coefficients directly from the polynomial.
            cx, cy = rotate(c.c, c.s, (-k) % 4)
            val = sign * c.delta + c.h * lo
            for u, v in [(a, a), (a, b), (b, b)]:
                check(cx * (1 - u * v) + cy * (u + v) >= val * (1 + u * v))
    check(j == 4 and not start)
