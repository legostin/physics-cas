"""Outward binary intervals and sparse second jets at a point.

All arithmetic, including exponentiation and the positive-definiteness
test, uses integers or rational numbers. Indices are coordinate numbers.
The entry (i,j) is the full partial derivative, even for i == j.
"""

from dataclasses import dataclass, field
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt

from .vacuum_series import Box

BITS = 224
ONE = 1 << BITS


@dataclass(frozen=True, slots=True)
class Enclosure:
    lo: int
    hi: int

    def __post_init__(self):
        if type(self.lo) is not int or type(self.hi) is not int or self.lo > self.hi:
            raise ValueError("Неверный двоичный интервал")

    def box(self):
        return Box(Q(self.lo, ONE), Q(self.hi, ONE))

    def __neg__(self):
        return Enclosure(-self.hi, -self.lo)

    def __add__(self, other):
        if not isinstance(other, Enclosure):
            if not isinstance(other, (int, Q)):
                return NotImplemented
            other = exact(other)
        return Enclosure(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if type(other) is int:
            a, b = self.lo * other, self.hi * other
            return Enclosure(a, b) if a <= b else Enclosure(b, a)
        if isinstance(other, Q):
            return (self * other.numerator).divide(other.denominator)
        if not isinstance(other, Enclosure):
            return NotImplemented
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        p = (a * c, a * d, b * c, b * d)
        return Enclosure(min(p) >> BITS, -((-max(p)) >> BITS))

    __rmul__ = __mul__

    def divide(self, n):
        if type(n) is not int or n <= 0:
            raise ValueError("Нужен положительный целый делитель")
        return Enclosure(self.lo // n, -(-self.hi // n))

    def inverse(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Интервал содержит нуль")
        return Enclosure((ONE * ONE) // self.hi, -(-(ONE * ONE) // self.lo))

    def __pow__(self, n):
        if type(n) is not int:
            raise TypeError("Нужен целый показатель")
        if n < 0:
            return self.inverse() ** (-n)
        if n == 0:
            return UNIT
        if n == 1:
            return self
        p = self ** (n // 2)
        return p * p if n % 2 == 0 else p * p * self

    def exp_negative(self):
        """exp(-x), 0 ≤ x ≤ 512, by alternating bounds and squaring.

        For y=x/4096 the normalised alternating tail at order 30
        belongs to [0,1]. Work downwards using R_(k-1) = 1 - y R_k/k.
        """
        if self.lo < 0 or self.hi > 512 * ONE:
            raise ValueError("Аргумент вне [0,512]")
        lo, hi = 0, ONE
        for k in range(30, 0, -1):
            d = k << (BITS + 12)
            lo, hi = ONE + ((-self.hi * hi) // d), ONE - (self.lo * lo) // d
        for _ in range(12):
            lo, hi = (lo * lo) >> BITS, -((-hi * hi) >> BITS)
        return Enclosure(lo, hi)


def exact(q):
    if type(q) is int:
        return Enclosure(q * ONE, q * ONE)
    if not isinstance(q, Q):
        raise TypeError("Ожидалось рациональное число")
    n = q.numerator * ONE
    return Enclosure(n // q.denominator, -(-n // q.denominator))


ZERO, UNIT = exact(0), exact(1)


@cache
def pi():
    """Machin formula with alternating arctangent bounds."""

    def angle(q):
        s = sum(Q((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(51))
        return Enclosure(exact(s - Q(1, 103 * q**103)).lo, exact(s).hi)

    return 16 * angle(5) - 4 * angle(239)


def combine(a, b):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, ZERO) + v
    return out


def scale(values, c):
    return {i: v * c for i, v in values.items()}


@dataclass(frozen=True, slots=True)
class Jet:
    value: Enclosure
    grad: dict = field(default_factory=dict)
    hess: dict = field(default_factory=dict)

    def __add__(self, other):
        if not isinstance(other, Jet):
            return Jet(self.value + other, self.grad, self.hess)
        return Jet(
            self.value + other.value, combine(self.grad, other.grad), combine(self.hess, other.hess)
        )

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(self.value * other, scale(self.grad, other), scale(self.hess, other))
        a, b = self.value, other.value
        g = combine(scale(self.grad, b), scale(other.grad, a))
        h = combine(scale(self.hess, b), scale(other.hess, a))
        for i, x in self.grad.items():
            for j, y in other.grad.items():
                k = (i, j) if i <= j else (j, i)
                h[k] = h.get(k, ZERO) + x * y * (2 if i == j else 1)
        return Jet(a * b, g, h)

    __rmul__ = __mul__

    def unary(self, value, first, second):
        h = scale(self.hess, first)
        for i, j in combinations_with_replacement(sorted(self.grad), 2):
            h[i, j] = h.get((i, j), ZERO) + self.grad[i] * self.grad[j] * second
        return Jet(value, scale(self.grad, first), h)

    def __pow__(self, n):
        if type(n) is not int:
            raise TypeError("Нужен целый показатель")
        if n == 0:
            return Jet(UNIT)
        if n == 1:
            return self
        return self.unary(
            self.value**n, n * self.value ** (n - 1), n * (n - 1) * self.value ** (n - 2)
        )

    def exp_zero(self):
        if self.value != ZERO:
            raise ValueError("Экспонента здесь вычисляется в нуле")
        return self.unary(UNIT, UNIT, UNIT)


def axis(i):
    return Jet(ZERO, {i: UNIT})


def sqrt_hi(q, grid=10**30):
    if not isinstance(q, (int, Q)) or q < 0:
        raise ValueError("Нужно неотрицательное рациональное число")
    lower = isqrt((q.numerator * grid**2) // q.denominator)
    return Q(lower + int(lower**2 * q.denominator < q.numerator * grid**2), grid)


def ldl(entries, n, margin, slack=0):
    """Interval LDLᵀ. Optionally subtract the row sum of a uniform entry error."""
    if not isinstance(margin, (int, Q)) or not isinstance(slack, (int, Q)) or slack < 0:
        raise ValueError("Нужны точные границы")
    m = entries.copy()
    pivots = []
    for i in range(n):
        pivot = m.get((i, i), ZERO) - (margin + n * slack)
        if pivot.lo <= 0:
            raise ArithmeticError("Положительность матрицы не доказана")
        pivots.append(pivot)
        inv = pivot.inverse()
        for j, k in combinations_with_replacement(range(i + 1, n), 2):
            m[j, k] = m.get((j, k), ZERO) - m.get((i, j), ZERO) * m.get((i, k), ZERO) * inv
    return pivots


def gram(entries, n, margin, slack=0, grid=10**12):
    """Round outward to an integer centre ±1. Find a Gram witness.

    Cholesky rounding is only a heuristic for *finding* B. All integer
    second moments of the resulting witness are checked independently.
    """
    if not isinstance(margin, (int, Q)) or not isinstance(slack, (int, Q)) or slack < 0:
        raise ValueError("Нужны точные границы")
    a = [[0] * n for _ in range(n)]
    for i, j in combinations_with_replacement(range(n), 2):
        box = entries.get((i, j), ZERO).box()
        u = round(grid * (box.lo + box.hi) / 2)
        if not (u - 1 <= grid * (box.lo - slack) <= grid * (box.hi + slack) <= u + 1):
            raise ArithmeticError("Недостаточная точность для целочисленной матрицы")
        a[i][j] = a[j][i] = u
    d = round(grid * (margin + Q(1, 1000)))
    b = [[0] * n for _ in range(n)]

    def dot(i, j):
        return sum(x * y for x, y in zip(b[i], b[j], strict=True))

    for i in range(n):
        for j in range(i):
            b[i][j] = round(Q(a[i][j] - dot(i, j), b[j][j]))
        v = a[i][i] - dot(i, i) - d
        if v <= 0:
            raise ArithmeticError("Не найдено разложение положительной матрицы")
        b[i][i] = isqrt(v)
    k = max(abs(a[i][j] - dot(i, j) - d * (i == j)) for i in range(n) for j in range(n))
    if d - n * (k + 1) < margin * grid:
        raise ArithmeticError("Погрешность разложения слишком велика")
    return {"hessian": a, "factor": b, "grid": grid, "diagonal": d, "residual": k}
