"""Radial profile observations in boxes with shared affine calibrations."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .bridge_models import num
from .expressions import symbols


def check(ok, message="Проверьте данные или сертификат profile"):
    if not ok:
        raise ValueError(message)


def pair(value):
    if isinstance(value, str):
        a = b = num(value)
    else:
        check(isinstance(value, list) and len(value) == 2)
        a, b = map(num, value)
        check(a <= b, "Перепутаны границы интервала")
    return a, b


@dataclass(frozen=True)
class Row:
    name: str
    x: tuple
    y: tuple | None
    weight: Q
    coeff: tuple
    upper: tuple


@dataclass(frozen=True)
class Problem:
    names: tuple
    bounds: tuple
    limits: tuple
    shapes: tuple
    data: tuple
    tests: tuple
    extra: Q


def read(spec):
    keys = {"data", "shapes"}
    check(
        isinstance(spec, dict)
        and keys <= set(spec) <= keys | {"tests", "bounds", "limits", "extra"}
    )
    raw = spec.get("bounds", {})
    check(isinstance(raw, dict) and len(raw) <= 8)
    names = list(raw)
    symbols(names)
    bounds = tuple(map(pair, raw.values()))

    def coeff(values):
        # Names, not table order, bind calibration coefficients across JSON/TOML.
        check(isinstance(values, dict) and set(values) <= set(names))
        return tuple(num(values.get(k, "0")) for k in sorted(names))

    raw_limits = spec.get("limits", [])
    check(isinstance(raw_limits, list) and len(raw_limits) <= 32)
    limits = []
    for r in raw_limits:
        check(isinstance(r, list) and len(r) == 2)
        limits.append((coeff(r[0]), num(r[1])))
    shapes = spec["shapes"]
    check(isinstance(shapes, list) and 1 <= len(shapes) <= 11)
    check(all(type(s) is int and 1 <= s <= 8 or s in ("zero", "rising", "linear") for s in shapes))
    check(len(set(shapes)) == len(shapes))
    data, tests = [], []
    for label, dest, limit in (("data", data, 256), ("tests", tests, 32)):
        values = spec.get(label, [])
        check(isinstance(values, list) and len(values) <= limit)
        for row in values:
            check(
                isinstance(row, list)
                and (len(row) in (4, 5) or (label == "data" and len(row) == 6))
            )
            tag, x, y, w = row[:4]
            x = pair(x)
            y = None if label == "tests" and y == "?" else pair(y)
            w = num(w)
            check(x[0] > 0 and w >= 0, "Нужны положительное расстояние и неотрицательный вес")
            a = coeff(row[4] if len(row) >= 5 else {})
            b = coeff(row[5]) if len(row) == 6 else a
            dest.append(Row(tag, x, y, w, a, b))
    check(data, "Не заданы обучающие измерения")
    symbols([r.name for r in data + tests])
    extra = num(spec.get("extra", "0"))
    check(extra >= 0)
    indexed = dict(zip(names, bounds, strict=True))
    return Problem(
        tuple(sorted(names)),
        tuple(indexed[x] for x in sorted(names)),
        tuple(limits),
        tuple(shapes),
        tuple(data),
        tuple(tests),
        extra,
    )
