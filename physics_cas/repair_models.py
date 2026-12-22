"""Compile a frozen law and a dimensioned family of corrections into bands."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from .bridge_models import num
from .expressions import symbols
from .scaling_laws import integer


def check(ok, message="Проверьте условия поиска repair"):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Term:
    powers: tuple
    shifts: tuple

    def value(self, x):
        v = Q(1)
        for n, s, t in zip(self.powers, self.shifts, x, strict=True):
            check(not (n < 0 and t == -s), "Полюс в библиотеке. Проверьте аргументы и степени")
            if n:
                v *= (t + s) ** n
        return v

    def show(self, names):
        terms = []
        for x, n, s in zip(names, self.powers, self.shifts, strict=True):
            if n:
                atom = f"({x}+{s})" if s else x
                terms.append(atom if n == 1 else f"{atom}^({n})")
        return "*".join(terms) or "1"


@dataclass(frozen=True)
class Band:
    name: str
    row: tuple
    fixed: Q
    y: Q | None
    width: Q

    @property
    def residual(self):
        return self.y - self.fixed


@dataclass(frozen=True)
class Problem:
    names: tuple
    units: tuple
    target: tuple
    base: tuple
    terms: tuple
    train: tuple
    test: tuple
    budget: int


def difference(a, b):
    return Band(
        a.name + "-" + b.name,
        tuple(x - y for x, y in zip(a.row, b.row, strict=True)),
        a.fixed - b.fixed,
        None if a.y is None else a.y - b.y,
        a.width + b.width,
    )


def read(data):
    req = {"variables", "units", "target", "powers", "series"}
    check(
        isinstance(data, dict)
        and req <= set(data) <= req | {"fixed", "order", "max_terms", "shifts"},
        "Проверьте поля опыта repair",
    )
    names = data["variables"]
    symbols(names)
    n = len(names)
    check(1 <= n <= 7)
    target = data["target"]
    check(isinstance(target, list) and 1 <= len(target) <= 8)
    for key in ("units", "powers"):
        check(isinstance(data[key], list) and len(data[key]) == n)
    for row in [*data["units"], target]:
        check(
            isinstance(row, list)
            and len(row) == len(target)
            and all(type(v) is int and abs(v) <= 32 for v in row)
        )
    units = tuple(map(tuple, data["units"]))
    target = tuple(target)

    def dimension(p):
        return tuple(
            sum(v * k for v, k in zip(col, p, strict=True)) for col in zip(*units, strict=True)
        )

    fixed = data.get("fixed", [])
    check(isinstance(fixed, list) and len(fixed) <= 32)
    base = []
    for row in fixed:
        check(
            isinstance(row, list)
            and len(row) == n + 1
            and all(type(i) is int and abs(i) <= 10 for i in row[1:])
        )
        p = tuple(row[1:])
        check(dimension(p) == target, "Неверная размерность исходного члена")
        base.append((num(row[0]), Term(p, (Q(0),) * n)))
    check(len({t for _, t in base}) == len(base))
    shifts = data.get("shifts", [["0"] for _ in names])
    check(isinstance(shifts, list) and len(shifts) == n)
    axes = []
    for interval, shift, unit in zip(data["powers"], shifts, units, strict=True):
        check(
            isinstance(interval, list)
            and len(interval) == 2
            and all(type(k) is int for k in interval)
        )
        lo, hi = interval
        check(-10 <= lo <= hi <= 10 and isinstance(shift, list) and 1 <= len(shift) <= 16)
        choices = tuple(map(num, shift))
        check(len(set(choices)) == len(choices) and min(choices) >= 0)
        check(not any(choices) or not any(unit), "Числовой сдвиг требует безразмерного аргумента")
        axes.append([(k, s) for k in range(lo, hi + 1) for s in (choices if k else (Q(0),))])
    check(prod(map(len, axes)) <= 500000, "Слишком много комбинаций степеней")
    order = integer(data, "order", 6, 1, 24)
    terms = []
    for combination in product(*axes):
        p, s = zip(*combination, strict=True)
        if sum(map(abs, p)) <= order and dimension(p) == target:
            term = Term(p, s)
            if all(t != term for _, t in base):
                terms.append(term)
    check(len(terms) <= 512, "В библиотеке больше 512 слагаемых")
    groups = data["series"]
    check(isinstance(groups, list) and 1 <= len(groups) <= 128)
    bands = {"train": [], "test": []}
    labels = []
    for g in groups:
        check(isinstance(g, dict) and set(g) == {"name", "part", "offset", "rows"})
        labels.append(g["name"])
        check(g["part"] in ("train", "test") and type(g["offset"]) is bool)
        values = g["rows"]
        check(isinstance(values, list) and 1 + int(g["offset"]) <= len(values) <= 128)
        count = len(values)
        if g["offset"]:
            count = count * (count - 1) // 2
        check(len(bands[g["part"]]) + count <= 128, "Слишком много ограничений после вычитания")
        rows = []
        keys = []
        for v in values:
            check(isinstance(v, list) and len(v) == n + 3)
            keys.append(v[0])
            x = tuple(map(num, v[1:-2]))
            y = None if v[-2] == "?" and g["part"] == "test" else num(v[-2])
            w = num(v[-1])
            check(w >= 0, "Отрицательная погрешность")
            prediction = sum((c * t.value(x) for c, t in base), Q(0))
            rows.append(
                Band(f"{g['name']}.{v[0]}", tuple(t.value(x) for t in terms), prediction, y, w)
            )
        symbols(keys)
        dest = bands[g["part"]]
        if g["offset"]:
            check(
                len({r.y is None for r in rows}) == 1, "Для общей точки отсчёта откройте всю серию"
            )
            # A common offset exists iff its closed intervals intersect pairwise.
            dest.extend(difference(b, a) for a, b in combinations(rows, 2))
        else:
            dest.extend(rows)
    symbols(labels)
    check(
        1 <= len(bands["train"]) <= 128 and len(bands["test"]) <= 128,
        "Нужно 1–128 обучающих ограничений и до 128 проверочных",
    )
    return Problem(
        tuple(names),
        units,
        target,
        tuple(base),
        tuple(terms),
        tuple(bands["train"]),
        tuple(bands["test"]),
        integer(data, "max_terms", 2, 0, 5),
    )
