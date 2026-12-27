"""Enclose both eigenvalues of a symmetric 2 by 2 matrix over a parameter box.

Each input term is a product of two linear forms. Their coefficients are
multiaffine functions, specified at all corners in lexicographic order.
Keep unnormalized Bernstein coefficients so multiplying polynomials is
integer convolution. In particular the determinant keeps its cancellations.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt, lcm

PRECISION = 10**12


@lru_cache(maxsize=4)
def corners(n):
    if type(n) is not int or not 0 <= n <= 3:
        raise ValueError("Нужно от нуля до трёх независимых параметров")
    # Up to four factors, so adding these indices produces no carries.
    return tuple(sum(a * 5**i for i, a in enumerate(d)) for d in product(range(2), repeat=n))


@dataclass(frozen=True)
class Matrix:
    """The quadratic form a x² + 2 b x y + c y² divided by h > 0."""

    a: int
    b: int
    c: int
    h: int

    def value(self, x, y):
        return Q(self.a * x * x + 2 * self.b * x * y + self.c * y * y, self.h * (x * x + y * y))

    def witness(self):
        """A short rational direction near the low eigenvector."""
        if not self.b:
            return (1, 0) if self.a <= self.c else (0, 1)
        disc = (self.a - self.c) ** 2 + 4 * self.b**2
        root = isqrt(disc * PRECISION**2)
        t = Q(-2 * self.b * PRECISION, abs(self.a - self.c) * PRECISION + root)
        t = t.limit_denominator(10**8)
        # Compare with an axis and the unshortened ratio as well if
        # rounding obscured an actual negative determinant.
        if self.a * self.c < self.b**2 and min(self.a, self.c) >= 0:
            if self.a <= self.c and self.value(t.denominator, t.numerator) >= 0:
                return self.c, -self.b
            if self.c < self.a and self.value(t.numerator, t.denominator) >= 0:
                return -self.b, self.a
        return (t.denominator, t.numerator) if self.a <= self.c else (t.numerator, t.denominator)


def compile_forms(n, terms):
    """Return coefficients of the entries and the associated constant polynomial."""
    ids = corners(n)
    terms = list(terms)
    if not terms or any(
        len(u) != len(ids) or len(v) != len(ids) or type(k) is not int for k, u, v in terms
    ):
        raise ValueError("Не заданы коэффициенты всех вершин")
    l = lcm(*(x.denominator for _, u, _ in terms for row in u for x in row))
    r = lcm(*(x.denominator for _, _, v in terms for row in v for x in row))

    def scale(u, factor):
        return [(int(a * factor), int(b * factor)) for a, b in u]

    data = [(k, scale(u, l), scale(v, r)) for k, u, v in terms]
    points = {}
    for i, a in enumerate(ids):
        for j, b in enumerate(ids):
            z = points.setdefault(a + b, [0, 0, 0, 0])
            for k, u, v in data:
                x, y = u[i]
                s, t = v[j]
                z[0] += 2 * k * x * s
                z[1] += k * (x * t + y * s)
                z[2] += 2 * k * y * t
            z[3] += 2 * l * r
    return {i: Matrix(*row) for i, row in sorted(points.items())}


def characteristic(entries):
    """det(M - λI) and tr(M - λI) use the *same* degree-four basis."""
    points = {}
    for i, u in entries.items():
        for j, v in entries.items():
            s = points.setdefault(i + j, [0, 0, 0])
            s[0] += u.a * v.c - u.b * v.b
            s[1] += (u.a + u.c) * v.h
            s[2] += u.h * v.h
    return points


def enclose(d, t, h):
    """At the returned bounds the determinant is nonnegative, with trace of known sign."""
    delta = t * t - 4 * d * h
    # A negative discriminant means this determinant coefficient is
    # positive everywhere. It is enough to keep the trace sign.
    upper = 1 + isqrt(delta * PRECISION**2 - 1) if delta > 0 else 0
    lo = (t * PRECISION - upper) // (2 * h)
    hi = -((-t * PRECISION - upper) // (2 * h))
    return lo, hi


def spectrum(n, terms):
    entries = compile_forms(n, terms)
    coeffs = characteristic(entries)
    bounds = [enclose(*row) for row in coeffs.values()]
    lo = min(v[0] for v in bounds)
    hi = max(v[1] for v in bounds)
    for d, t, h in coeffs.values():
        if not (2 * h * lo <= t * PRECISION <= 2 * h * hi) or any(
            d * PRECISION**2 - t * PRECISION * x + h * x**2 < 0 for x in (lo, hi)
        ):
            raise ArithmeticError("Не удалось проверить спектральную оценку")
    return Q(lo, PRECISION), Q(hi, PRECISION), [entries[2 * i] for i in corners(n)]
