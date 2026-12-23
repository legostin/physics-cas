"""Enumerate primitive binomial and trinomial supports on a positive orthant."""

from dataclasses import dataclass
from itertools import combinations
from math import comb, gcd

from .bridge_models import num
from .enclose_family import Band
from .expressions import symbols
from .scaling_laws import integer, term


def check(ok, msg="Проверьте входные данные implicit"):
    if not ok:
        raise ValueError(msg)


def interval(value):
    if not isinstance(value, list):
        value = [value, value]
    check(len(value) == 2)
    lo, hi = map(num, value)
    check(0 < lo <= hi, "Нужны положительные значения")
    return Band(lo, hi)


@dataclass(frozen=True)
class Model:
    lhs: tuple
    rhs: tuple

    @property
    def powers(self):
        p = [tuple(a - b for a, b in zip(m, self.lhs, strict=True)) for m in self.rhs]
        return p[0], p[-1]

    def describe(self, names):
        def monomial(m):
            return "*".join(term(k, n) for k, n in zip(names, m, strict=True) if n) or "1"

        rhs = " + ".join(
            f"c{i + 1}*{monomial(m)}" if any(m) else f"c{i + 1}" for i, m in enumerate(self.rhs)
        )
        return {
            "lhs": list(self.lhs),
            "rhs": [list(m) for m in self.rhs],
            "law": monomial(self.lhs) + " = " + rhs,
        }


def monomials(n, d):
    if n == 0:
        yield ()
        return
    for j in range(d + 1):
        for rest in monomials(n - 1, d - j):
            yield (j, *rest)


def library(n, d):
    terms = list(monomials(n, d))
    for k in (2, 3):
        for group in combinations(terms, k):
            if not all(min(v) == 0 and max(v) > 0 for v in zip(*group, strict=True)):
                continue
            if k == 2:
                if gcd(*group[0], *group[1]) == 1:
                    yield Model(group[0], (group[1],))
            else:
                for j, lhs in enumerate(group):
                    yield Model(lhs, group[:j] + group[j + 1 :])


@dataclass(frozen=True)
class Problem:
    names: tuple
    degree: int
    pieces: int
    depth: int
    train: dict
    probes: dict
    opened: dict

    @property
    def library(self):
        return library(len(self.names), self.degree)


def read(spec):
    check(
        isinstance(spec, dict)
        and {"variables", "degree", "train"}
        <= set(spec)
        <= {"variables", "degree", "train", "probes", "opened", "pieces", "depth"}
    )
    names = spec["variables"]
    symbols(names)
    n = len(names)
    check(2 <= n <= 5 and not {"c1", "c2"}.intersection(names))
    d = integer(spec, "degree", None, 1, 7)
    check(comb(n + d, d) <= 40, "Слишком большая библиотека")
    pieces = integer(spec, "pieces", 1, 1, 8)
    depth = integer(spec, "depth", 6, 0, 11)

    def parse(raw):
        check(isinstance(raw, list))
        result = {}
        for row in raw:
            check(isinstance(row, list) and len(row) == n + 1)
            key = row[0]
            symbols([key])
            check(key not in result)
            result[key] = tuple(interval(v) for v in row[1:])
        return result

    train = parse(spec["train"])
    probes = parse(spec.get("probes", []))
    check(2 <= len(train) <= 64 and len(probes) <= 16 and not set(train) & set(probes))
    opened = {}
    if "opened" in spec:
        raw = spec["opened"]
        check(
            probes and isinstance(raw, dict) and set(raw) == set(probes),
            "Откройте все и только запланированные строки",
        )
        for key, row in probes.items():
            v = interval(raw[key])
            check(v.meet(row[-1]) == v, "Измерение вне заранее заданного окна")
            opened[key] = row[:-1] + (v,)
    return Problem(tuple(names), d, pieces, depth, train, probes, opened)
