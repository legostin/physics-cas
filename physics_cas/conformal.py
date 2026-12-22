"""Inverse Euler transforms in a conformal variable, with directed bounds."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise
from math import comb

import sympy as sp

from .validated import ONE, ZERO, Interval


def point(x):
    return Interval.point(sp.Rational(x))


def _add(a, b):
    return tuple(
        (a[i] if i < len(a) else ZERO) + (b[i] if i < len(b) else ZERO)
        for i in range(max(len(a), len(b)))
    )


def _times(a, t):
    return tuple(x * t for x in a)


def _mul(a, b):
    out = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = out[i + j] + x * y
    return tuple(out)


def _pow(x, n):
    u = ONE
    for _ in range(n):
        u = u * x
    return u


def _eval(poly, x):
    y = ZERO
    for v in reversed(poly):
        y = y * x + v
    return y


def _compose(poly, a, b):
    """Power coefficients after z = a + (b-a)t."""
    out = (poly[-1],)
    for c in reversed(poly[:-1]):
        out = _add(_mul(out, (a, b + -a)), (c,))
    return out


def _controls(poly):
    n = len(poly) - 1
    return tuple(
        sum((poly[k] * point(Q(comb(i, k), comb(n, k))) for k in range(i + 1)), ZERO)
        for i in range(n + 1)
    )


def split(controls):
    """de Casteljau at the midpoint."""
    left, right = [controls[0]], [controls[-1]]
    while len(controls) > 1:
        controls = tuple((a + b).divide(2) for a, b in pairwise(controls))
        left.append(controls[0])
        right.append(controls[-1])
    return tuple(left), tuple(reversed(right))


PLUS = (ONE, ONE)
MINUS = (ONE, -ONE)
SQUARE = _mul(PLUS, PLUS)


@dataclass(frozen=True)
class RationalCurve:
    """Numerator coefficients in ascending powers of z over (1+z)^m."""

    num: tuple
    m: int = 0

    def at(self, z):
        return _eval(self.num, z) * _pow((ONE + z).inverse(), self.m)

    def _prime(self):
        derivative = tuple(v * point(i) for i, v in enumerate(self.num) if i)
        return _add(_mul(derivative, PLUS), _times(self.num, point(-self.m)))

    def undo(self, j, eta):
        # x dz/dx = ((1+z)^2 - eta (1-z)^2) (1-z) / (4(1+z)).
        h = _mul(_add(SQUARE, _times(_mul(MINUS, MINUS), -eta)), MINUS)
        extra = _times(_mul(self._prime(), h), point(Q(1, 4 * j)))
        return RationalCurve(_add(_mul(self.num, SQUARE), extra), self.m + 2)

    def derivative(self, factor):
        # d/dy, with y = s x. factor = 1/(4 s b²).
        h = _mul(_mul(MINUS, MINUS), MINUS)
        return RationalCurve(_times(_mul(self._prime(), h), factor), self.m + 2)

    def controls(self, l, r):
        return _controls(_compose(self.num, l, r))


@dataclass(frozen=True)
class Map:
    cut: Q
    span: Q

    @property
    def b2(self):
        return Interval.root(sp.Rational(self.cut * (self.cut + self.span)), 2)

    def z(self, x):
        a = Interval.root(sp.Rational(self.cut + x), 2)
        b = Interval.root(sp.Rational(self.cut * (self.cut + self.span)), 4)
        return (a + -b) * (a + b).inverse()

    def normalized(self, profile):
        p = tuple(map(point, profile))
        n = _eval(p, self.z(Q(0)))
        if n.lo <= 0:
            raise ValueError("Не подтверждена положительная нормировка профиля")
        return RationalCurve(_times(p, n.inverse()))

    def basis(self, profiles, law):
        eta = point(self.cut) * self.b2.inverse()
        factor = (point(4 * law.scale) * self.b2).inverse()
        out = []
        for profile in profiles:
            f = self.normalized(profile)
            for j in law.powers:
                f = f.undo(j, eta)
            first = f.derivative(factor)
            out.append((f, first, first.derivative(factor)))
        return tuple(zip(*out, strict=True))
