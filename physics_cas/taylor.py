"""Exact Taylor arithmetic at a regular point. Orders count known coefficients minus one."""

from dataclasses import dataclass
from math import prod

import sympy as sp

from .frame_series import compose, power, product


def rational(value):
    q = sp.sympify(value)
    if not q.is_Rational:
        raise ValueError("Для этого расчёта нужны рациональные коэффициенты")
    return q


@dataclass(frozen=True)
class Jet:
    """Ordinary coefficients (the factorial is already divided out), modulo x^(order+1)."""

    c: tuple

    def __post_init__(self):
        if not self.c:
            raise ValueError("Неизвестен даже постоянный коэффициент")
        object.__setattr__(self, "c", tuple(map(rational, self.c)))

    @classmethod
    def constant(cls, a, n):
        if n < 0:
            raise ValueError("Отрицательный порядок")
        return cls((a,) + (sp.S.Zero,) * n)

    @classmethod
    def coordinate(cls, a, n):
        return cls((a, 1) + (sp.S.Zero,) * (n - 1)) if n else cls((a,))

    @property
    def order(self):
        return len(self.c) - 1

    @property
    def first(self):
        return next((i for i, v in enumerate(self.c) if v), None)

    def cut(self, n):
        if not 0 <= n <= self.order:
            raise ValueError("Недостаточная точность ряда")
        return Jet(self.c[: n + 1])

    def __add__(self, b):
        if isinstance(b, Jet):
            return Jet(tuple(a + v for a, v in zip(self.c, b.c)))
        return Jet((self.c[0] + rational(b),) + self.c[1:])

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, Jet):
            return Jet(product(self.c, b.c, min(self.order, b.order)))
        b = rational(b)
        return Jet(tuple(v * b for v in self.c))

    __rmul__ = __mul__

    def __pow__(self, k):
        if not isinstance(k, (int, sp.Integer)):
            raise TypeError("Нужна целая степень")
        if not k:
            return Jet.constant(1, self.order)
        if self.c[0]:
            return Jet(power(self.c, k))
        if k < 0:
            raise ValueError("Деление на нулевой постоянный член")
        if k == 1:
            return self
        half = self ** (k // 2)
        square = half * half
        return square * self if k % 2 else square

    def __truediv__(self, b):
        if isinstance(b, Jet):
            return self * b**-1
        return self * (rational(b) ** -1)

    def __rtruediv__(self, b):
        return self**-1 * b

    def sqrt(self):
        """Positive analytic square root at a regular positive constant."""
        if self.c[0] <= 0:
            raise ValueError("Нужен положительный постоянный член под корнем")
        return Jet(power(self.c, sp.Rational(1, 2)))

    def derivative(self):
        return Jet(tuple(k * u for k, u in enumerate(self.c) if k))

    def integral(self, start=0):
        return Jet((start,) + tuple(u / (k + 1) for k, u in enumerate(self.c)))

    def at(self, inner):
        if inner.c[0]:
            raise ValueError("Подстановка требует нулевого свободного члена")
        return Jet(compose(self.c, inner.c, min(self.order, inner.order)))

    def reverse(self):
        if self.c[0] or not self.order or not self.c[1]:
            raise ValueError("Нет регулярной локальной обратной функции")
        rev = [sp.S.Zero, 1 / self.c[1]]
        for k in range(2, self.order + 1):
            rev.append(-compose(self.c, rev + [sp.S.Zero], k)[k] / self.c[1])
        result = Jet(rev)
        if self.at(result) != Jet.coordinate(0, self.order):
            raise ArithmeticError("Ошибка обращения ряда")
        return result

    def strings(self):
        return list(map(str, self.c))


def solve(rhs, initial, order):
    """Regular explicit first-order system. Pass rhs(t, *state) and values at t=0."""
    if type(order) is not int or order < 0:
        raise ValueError("Проверьте порядок ряда")
    state = tuple(Jet((u,)) for u in initial)
    for k in range(order):
        slopes = rhs(Jet.coordinate(0, k), *state)
        state = tuple(
            Jet(y.c + (v.cut(k).c[k] / (k + 1),)) for y, v in zip(state, slopes, strict=True)
        )
    return state


def evaluate(expressions, env):
    """Evaluate the exact rational expression language on jets, sharing common terms."""
    order = min(v.order for v in env.values())
    values = dict(env)

    def ev(e):
        if e not in values:
            if e.is_Rational:
                term = Jet.constant(e, order)
            elif e.is_Add:
                term = sum(map(ev, e.args))
            elif e.is_Mul:
                term = prod(map(ev, e.args))
            elif e.is_Pow and e.exp.is_Integer:
                term = ev(e.base) ** e.exp
            else:
                raise ValueError("Ожидалась рациональная функция")
            values[e] = term
        return values[e]

    return tuple(map(ev, expressions))
