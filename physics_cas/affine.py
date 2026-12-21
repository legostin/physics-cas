"""Correlated affine enclosures in normalized parameters on a fixed-point grid."""

from dataclasses import dataclass

import sympy as sp

from .validated import UNIT, Interval, Unresolved


def up(n, d):
    return -(-n // d)


@dataclass(frozen=True, slots=True)
class Form:
    """(c + row·z + [-err, err]) / UNIT, with a shared z in [-1,1]^n."""

    c: int
    row: tuple
    err: int

    def __post_init__(self):
        if self.err < 0:
            raise ArithmeticError("Отрицательная погрешность")
        if (abs(self.c) + self.radius).bit_length() > 8192:
            raise Unresolved("Слишком широкая аффинная оценка")

    @classmethod
    def constant(cls, interval, size):
        if isinstance(interval, cls):
            if len(interval.row) != size:
                raise ValueError("Разные размерности аффинных форм")
            return interval
        mid = (interval.lo + interval.hi) // 2
        return cls(mid, (0,) * size, interval.hi - mid)

    @classmethod
    def variable(cls, span, size, j):
        # Round the center and radius independently, enclosing both rounding errors.
        center = Interval.point(span.mid())
        scale = Interval.point((span.hi - span.lo) * sp.Rational(1, 2))
        return cls(
            center.lo,
            tuple(scale.lo if i == j else 0 for i in range(size)),
            center.hi - center.lo + scale.hi - scale.lo,
        )

    @classmethod
    def rounded(cls, c, row, err, d):
        # Rounding each coefficient down contributes at most one grid unit times |z_i|.
        q, r = divmod(c, d)
        coefficients = []
        for x in row:
            y, rem = divmod(x, d)
            coefficients.append(y)
            r += rem
        return cls(q, tuple(coefficients), up(err + r, d))

    @property
    def radius(self):
        return sum(map(abs, self.row)) + self.err

    @property
    def lo(self):
        return self.c - self.radius

    @property
    def hi(self):
        return self.c + self.radius

    def interval(self):
        return Interval(self.lo, self.hi)

    def fractions(self):
        return (
            sp.Rational(self.c, UNIT),
            tuple(sp.Rational(v, UNIT) for v in self.row),
            sp.Rational(self.err, UNIT),
        )

    def __neg__(self):
        return Form(-self.c, tuple(-x for x in self.row), self.err)

    def __add__(self, other):
        if isinstance(other, Interval):
            if other.lo == other.hi:
                return Form(self.c + other.lo, self.row, self.err)
            other = Form.constant(other, len(self.row))
        return Form(
            self.c + other.c,
            tuple(a + b for a, b in zip(self.row, other.row, strict=True)),
            self.err + other.err,
        )

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, Interval):
            if other.lo == other.hi:
                k = other.lo
                if k == UNIT:
                    return self
                if k == -UNIT:
                    return -self
                return Form.rounded(self.c * k, (x * k for x in self.row), abs(k) * self.err, UNIT)
            other = Form.constant(other, len(self.row))
        row = (self.c * b + other.c * a for a, b in zip(self.row, other.row, strict=True))
        err = abs(self.c) * other.err + abs(other.c) * self.err + self.radius * other.radius
        return Form.rounded(self.c * other.c, row, err, UNIT)

    __rmul__ = __mul__

    def divide(self, n):
        if n <= 0:
            raise ValueError("Нужен положительный делитель")
        return Form.rounded(self.c, self.row, self.err, n)

    def inverse(self):
        # 1/(c+d) = 1/c - d/c² + d²/(c²(c+d)). All inputs in raw units.
        radius = self.radius
        margin = abs(self.c) - radius
        if margin <= 0:
            raise Unresolved("Не исключён полюс аффинной формы")
        factor = UNIT**2
        err = factor * self.err + up(factor * radius**2, margin)
        return Form.rounded(factor * self.c, (-factor * a for a in self.row), err, self.c**2)


@dataclass(frozen=True)
class Correlated:
    """Use the validated ODE tube for the time remainder, retaining parameter dependence."""

    system: object
    size: int

    def advance(self, at, state, step, order):
        tube = self.system.tube(at, [v.interval() for v in state], step)
        start = self.system.coefficients([Interval.point(at), *state], order - 1)
        remainder = self.system.coefficients(tube, order)
        dt = Interval.point(step)
        result = []
        for terms, bounds in zip(start, remainder, strict=True):
            value = bounds[-1]
            for term in reversed(terms):
                value = term + dt * value
            result.append(value)
        return result

    def observe(self, at, state):
        return {k: Form.constant(v, self.size) for k, v in self.system.observe(at, state).items()}
