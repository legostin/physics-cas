"""Bernus et al. (2023), eqs. 19–22 and the Coulomb term of Damour & Donoghue."""

import sympy as sp

from .bands import ZERO, rational
from .expressions import symbols
from .measure_models import number

DIGITS = 8


def rounded(base, coefficient, a):
    """Round base + coefficient / cbrt(a) to nearest, ties toward +∞.

    The cube is monotone even for negative arguments. Rational comparisons
    avoid treating a floating point approximation near a tie as exact.
    """
    scale = 10**DIGITS
    limit = coefficient**3 / a

    def above(k):
        return (sp.Rational(2 * k - 1, 2 * scale) - base) ** 3 <= limit

    left, right = -scale, scale + 1
    if not above(left) or above(right):
        raise ValueError("Чувствительность вне диапазона модели")
    while right - left > 1:
        mid = (left + right) // 2
        if above(mid):
            left = mid
        else:
            right = mid
    return sp.Rational(left, scale)


def atom(a, z):
    a, z = rational(a), rational(z)
    if not 1 <= z <= a <= 300:
        raise ValueError("Для атома требуется 1 ≤ Z ≤ A ≤ 300")
    fraction = z / a
    asym = 1 - 2 * fraction
    coulomb = fraction * (z - 1)
    return {
        "coulomb": rounded(ZERO, sp.Rational(77, 100000) * coulomb, a),
        "q": rounded(
            -(asym**2) / 50, -sp.Rational(36, 1000) - sp.Rational(14, 100000) * coulomb, a
        ),
        "delta": sp.Rational(17, 10000) * asym,
        "electron": sp.Rational(55, 100000) * fraction,
        "alpha": rounded(sp.Rational(82, 100000) * fraction, sp.Rational(77, 100000) * coulomb, a),
    }


def compile_materials(spec, channels):
    if not isinstance(spec, dict) or not 1 <= len(spec) <= 80:
        raise ValueError("Нужна таблица материалов до 80 строк")
    symbols(list(spec))
    if not set(channels) <= {"q", "alpha", "delta", "electron", "coulomb"}:
        raise ValueError("Для materials допустимы q, alpha, delta, electron и coulomb")
    compiled = {}

    def resolve(name, path):
        if name in compiled:
            return compiled[name]
        if name not in spec or name in path:
            raise ValueError("Неизвестный компонент или цикл в смеси")
        data = spec[name]
        if not isinstance(data, dict):
            raise TypeError("Проверьте запись материала")
        if set(data) == {"A", "Z"}:
            values = atom(number(data["A"]), number(data["Z"]))
            result = tuple(values[k] for k in channels)
        elif set(data) == {"mix"} and isinstance(data["mix"], dict) and data["mix"]:
            components = {s: number(x) for s, x in sorted(data["mix"].items())}
            if min(components.values()) <= 0:
                raise ValueError("Задайте положительные относительные массы")
            total = sum(components.values(), ZERO)
            parts = [(m / total, resolve(k, path | {name})) for k, m in components.items()]
            result = tuple(sum(w * r[j] for w, r in parts) for j in range(len(channels)))
        else:
            raise ValueError("Для материала задайте A и Z или смесь mix")
        compiled[name] = result
        return result

    return {name: resolve(name, set()) for name in sorted(spec)}


def pair(names, materials):
    if (
        not isinstance(names, list)
        or len(names) != 2
        or not all(isinstance(k, str) and k in materials for k in names)
    ):
        raise ValueError("Нужны два известных материала в pair")
    a, b = (materials[k] for k in names)
    return tuple(1000 * (x - y) for x, y in zip(a, b, strict=True))
