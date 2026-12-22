"""Dimensioned local parameter maps for heterogeneous experiments."""

import re
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from .expressions import symbols
from .scaling_laws import integer, powers


def check(ok, message="Проверьте условия поиска bridge"):
    if not ok:
        raise ValueError(message)


def num(s):
    check(
        isinstance(s, str)
        and re.fullmatch(r"-?[0-9]{1,80}(?:/[1-9][0-9]{0,79}|\.[0-9]{1,50})?", s),
        "Нужна точная десятичная или рациональная запись числа",
    )
    return Q(s)


def band(s):
    if isinstance(s, list):
        check(len(s) == 2)
        a, b = map(num, s)
        check(a <= b and a * b > 0, "Интервал отклика должен иметь определённый знак")
        return a, b
    return num(s), num(s)


def signed(x, k):
    return x**k if x >= 0 else -((-x) ** k)


@dataclass(frozen=True)
class Row:
    name: str
    axis: tuple
    values: tuple
    y: tuple | None

    def kernel(self, a):
        return self.axis[0] ** a - (self.axis[1] ** a if len(self.axis) == 2 else 0)


@dataclass(frozen=True)
class Domain:
    name: str
    variables: tuple
    units: tuple
    train: tuple
    test: tuple
    probes: tuple
    exchanges: tuple = ()


@dataclass(frozen=True)
class Problem:
    x: tuple
    y: tuple
    dim: tuple | None
    exponent: int
    power: int
    order: int
    terms: int
    tolerance: Q
    domains: tuple
    combined: tuple
    separation: str


def read(raw):
    required = {"axis_unit", "response_unit", "domain"}
    check(
        isinstance(raw, dict)
        and required
        <= set(raw)
        <= required
        | {
            "coefficient",
            "exponent",
            "power",
            "order",
            "terms",
            "tolerance",
            "combined",
            "separation",
        }
    )
    check(isinstance(raw["axis_unit"], list))
    size = len(raw["axis_unit"])
    check(1 <= size <= 8)

    def unit(v):
        check(
            isinstance(v, list)
            and len(v) == size
            and all(type(n) is int and abs(n) <= 32 for n in v)
        )
        return tuple(v)

    def vector(v, n):
        check(isinstance(v, list) and len(v) == n)
        return tuple(map(num, v))

    def axis(v):
        if isinstance(v, list):
            x, z = vector(v, 2)
            check(x > 0 and z > 0 and x != z)
            return (x, z)
        x = num(v)
        check(x > 0)
        return (x,)

    tolerance = num(raw.get("tolerance", "0"))
    check(0 <= tolerance < 1)
    domains = []
    check(isinstance(raw["domain"], list) and 1 <= len(raw["domain"]) <= 8)
    for d in raw["domain"]:
        keys = {"name", "variables", "units", "train"}
        check(isinstance(d, dict) and keys <= set(d) <= keys | {"test", "probes", "exchange"})
        symbols(d["variables"])
        n = len(d["variables"])
        check(1 <= n <= 7 and isinstance(d["units"], list) and len(d["units"]) == n)
        check(
            "r" not in d["variables"] and "C" not in d["variables"], "Имена r и C зарезервированы"
        )
        labels = []

        def rows(part, d=d, n=n, labels=labels):
            data = d.get(part, [])
            check(isinstance(data, list) and len(data) <= 500)
            out = []
            for row in data:
                check(isinstance(row, list) and len(row) == 2 + n + int(part != "probes"))
                labels.append(row[0])
                out.append(
                    Row(
                        row[0],
                        axis(row[1]),
                        vector(row[2 : n + 2], n),
                        None if part == "probes" else band(row[-1]),
                    )
                )
            return tuple(out)

        names = d["variables"]
        pairs = d.get("exchange", [])
        check(isinstance(pairs, list) and len(pairs) <= 21)
        exchanges = []
        for pair in pairs:
            check(isinstance(pair, list) and len(pair) == 2 and all(t in names for t in pair))
            i, j = map(names.index, pair)
            check(
                i != j and d["units"][i] == d["units"][j],
                "Переставлять можно только разные переменные одной размерности",
            )
            exchanges.append((i, j))
        domain = Domain(
            d["name"],
            tuple(names),
            tuple(map(unit, d["units"])),
            rows("train"),
            rows("test"),
            rows("probes"),
            tuple(exchanges),
        )
        check(
            any(r.y[0] != 0 for r in domain.train),
            "В каждой области нужен хотя бы один ненулевой обучающий отклик",
        )
        symbols(labels)
        domains.append(domain)
    symbols([d.name for d in domains])
    mix = raw.get("combined", [])
    check(isinstance(mix, list) and len(mix) <= 100 and (not mix or 2 <= len(domains) <= 4))
    combined = []
    for row in mix:
        check(isinstance(row, list) and len(row) == len(domains) + 3)
        values = tuple(vector(v, len(d.variables)) for d, v in zip(domains, row[2:-1], strict=True))
        combined.append(Row(row[0], axis(row[1]), values, band(row[-1])))
    symbols([r.name for r in combined])
    check(raw.get("separation", "off") in ("off", "train", "all"))
    return Problem(
        unit(raw["axis_unit"]),
        unit(raw["response_unit"]),
        unit(raw["coefficient"]) if "coefficient" in raw else None,
        integer(raw, "exponent", 4, 1, 8),
        integer(raw, "power", 2, 1, 6),
        integer(raw, "order", 4, 1, 6),
        integer(raw, "terms", 2, 1, 2),
        tolerance,
        tuple(domains),
        tuple(combined),
        raw.get("separation", "off"),
    )


def monomial(p, u):
    if any(not x and n < 0 for x, n in zip(u, p, strict=True)):
        return None
    return prod((x**n for x, n in zip(u, p, strict=True) if n), start=Q(1))


def render(p, names):
    items = []
    for n, s in zip(p, names, strict=True):
        if n:
            items.append(s if n == 1 else f"{s}^({n})")
    return "*".join(items) or "1"


@dataclass(frozen=True, order=True)
class Map:
    terms: tuple
    reciprocal: bool

    @property
    def cost(self):
        return (
            sum(abs(n) for _, p in self.terms for n in p)
            + len(self.terms)
            - 1
            + int(self.reciprocal)
        )

    def evaluate(self, u):
        value = Q(0)
        for sign, p in self.terms:
            v = monomial(p, u)
            if v is None:
                return None
            value += sign * v
        if self.reciprocal:
            return 1 / value if value else None
        return value

    def symmetric(self, i, j):
        for sign, p in self.terms:
            q = list(p)
            q[i], q[j] = q[j], q[i]
            if (sign, tuple(q)) not in self.terms:
                return False
        return True

    def describe(self, d):
        expr = ""
        for sign, p in self.terms:
            expr += (" - " if expr else "-") if sign < 0 else (" + " if expr else "")
            expr += render(p, d.variables)
        pairs = [
            [d.variables[i], d.variables[j]]
            for i, j in combinations(range(len(d.variables)), 2)
            if d.units[i] == d.units[j] and self.symmetric(i, j)
        ]
        return {
            "terms": [[s, *p] for s, p in self.terms],
            "reciprocal": self.reciprocal,
            "exchanges": pairs,
            "expression": f"1/({expr})" if self.reciprocal else expr,
        }


def library(domain, order):
    columns = defaultdict(list)
    for p in powers(len(domain.variables), order):
        dim = tuple(
            sum(a * b for a, b in zip(p, col, strict=True))
            for col in zip(*domain.units, strict=True)
        )
        columns[dim].append(p)
    return columns


def negate(dim):
    return tuple(-n for n in dim)


def maps(columns, dim, count):
    for p in columns.get(dim, ()):
        for sign in (1, -1):
            yield Map(((sign, p),), False)
    if count == 2:
        for inv in (False, True):
            for a, b in combinations(columns.get(negate(dim) if inv else dim, ()), 2):
                for u, v in product((1, -1), repeat=2):
                    yield Map(((u, a), (v, b)), inv)


def structures(p):
    cols = [library(d, p.order) for d in p.domains]
    common = set.intersection(*(set(c) for c in cols))
    volume = 0
    for k in range(1, p.power + 1):
        for a in range(-p.exponent, p.exponent + 1):
            for dim in sorted(common):
                coef = tuple(k * y - a * x - z for x, y, z in zip(p.x, p.y, dim, strict=True))
                if p.dim is not None and p.dim != coef:
                    continue
                # Powers come in opposite pairs. Each homogeneous group of n
                # terms gives 2n signed monomials and 8 * binomial(n,2) sums.
                counts = [len(c[dim]) for c in cols]
                totals = [2 * n + (4 * n * (n - 1) if p.terms == 2 else 0) for n in counts]
                volume += sum(n * len(d.train) for n, d in zip(totals, p.domains, strict=True))
                check(
                    volume <= 4_000_000,
                    "Слишком большой поиск. Укажите размерность коэффициента или уменьшите order",
                )
                yield k, a, dim, coef, totals, cols
