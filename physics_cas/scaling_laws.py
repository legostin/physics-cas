"""Dimension-aware implicit laws on positive data with independent box errors."""

import re
from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd, prod

from .expressions import symbols
from .layered import _number


def require(condition, message="Неверные данные для scaling"):
    if not condition:
        raise ValueError(message)


def number(s):
    if isinstance(s, str) and re.fullmatch(r"[0-9]{1,128}/[1-9][0-9]{0,127}", s):
        return Q(s)
    return Q(_number(s))


def integer(spec, key, default, low, high):
    x = spec.get(key, default)
    require(type(x) is int and low <= x <= high, f"Проверьте {key}")
    return x


def box(v):
    if isinstance(v, list):
        require(len(v) == 2)
        l, r = map(number, v)
    else:
        l = r = number(v)
    require(0 < l <= r, "Нужны положительные величины и упорядоченные границы")
    return l, r


@dataclass(frozen=True)
class Row:
    name: str
    x: tuple
    y: tuple | None = None


@dataclass(frozen=True)
class Problem:
    variables: tuple
    units: tuple
    coefficient: tuple | None
    kmax: int
    nmax: int
    order: int
    factor: Q
    error: Q
    train: tuple
    pool: tuple
    probes: tuple
    bits: int


def read(spec):
    req = {"variables", "units", "train"}
    require(
        isinstance(spec, dict)
        and req
        <= set(spec)
        <= req
        | {
            "coefficient",
            "power",
            "transition",
            "order",
            "factor",
            "error",
            "pool",
            "probes",
            "bits",
        }
    )
    names = spec["variables"]
    symbols(names)
    require(2 <= len(names) <= 6 and "C" not in names)
    units = spec["units"]
    require(isinstance(units, list) and len(units) == len(names) and isinstance(units[0], list))
    size = len(units[0])
    require(1 <= size <= 8)

    def dimension(row):
        require(
            isinstance(row, list)
            and len(row) == size
            and all(type(e) is int and abs(e) <= 32 for e in row)
        )
        return tuple(row)

    factor, error = number(spec.get("factor", "1")), number(spec.get("error", "1"))
    require(factor >= 1 and error >= 1, "Множители должны быть не меньше единицы")

    def group(key, low, high):
        data = spec.get(key, [])
        require(isinstance(data, list) and low <= len(data) <= high)
        out = []
        for raw in data:
            require(isinstance(raw, list) and len(raw) == len(names) + int(key != "probes"))
            y = None
            if key != "probes":
                y = box(raw[-1])
                if key == "pool":
                    require(y[0] == y[1], "Для скрытой строки задайте одно показание")
                    y = y[0] / error, y[1] * error
            out.append(Row(raw[0], tuple(box(v) for v in raw[1 : len(names)]), y))
        return tuple(out)

    train, pool, probes = group("train", 1, 5000), group("pool", 0, 16), group("probes", 0, 32)
    symbols([r.name for r in train + pool + probes])
    return Problem(
        tuple(names),
        tuple(map(dimension, units)),
        dimension(spec["coefficient"]) if "coefficient" in spec else None,
        integer(spec, "power", 3, 1, 8),
        integer(spec, "transition", 2, 0, 8),
        integer(spec, "order", 3, 0, 8),
        factor,
        error,
        train,
        pool,
        probes,
        integer(spec, "bits", 16, 4, 24),
    )


def powers(d, total):
    if not d:
        yield ()
        return
    for a in range(-total, total + 1):
        for tail in powers(d - 1, total - abs(a)):
            yield (a, *tail)


def term(name, n):
    return name if n == 1 else f"{name}^{n}"


@dataclass(frozen=True)
class Law:
    k: int
    n: int
    base: int | None
    powers: tuple
    dimension: tuple

    @property
    def complexity(self):
        return self.k + self.n + sum(map(abs, self.powers))

    def describe(self, variables):
        y = variables[-1]
        lhs = term(y, self.k)
        if self.n:
            lhs += f" * (1 - {term('(' + variables[self.base] + '/' + y + ')', self.n)})"
        rhs = " * ".join(
            ["C", *(term(x, a) for x, a in zip(variables[:-1], self.powers, strict=True) if a > 0)]
        )
        for x, a in zip(variables[:-1], self.powers, strict=True):
            if a < 0:
                rhs += " / " + term(x, -a)
        out = {
            "k": self.k,
            "n": self.n,
            "base": self.base,
            "powers": list(self.powers),
            "dimension": list(self.dimension),
            "cost": self.complexity,
            "formula": lhs + " = " + rhs,
        }
        if len(self.powers) == 1:
            a = self.powers[0]
            # For C>0. At either end the greater of baseline and pure power dominates.
            p = Q(a, self.k)
            out["slopes"] = [str(min(1, p)), str(max(1, p))] if self.n else [str(p)] * 2
        return out

    def corners(self, row):
        # Increasing baseline and product occur at the SAME corner.
        def end(i):
            w = prod(
                (
                    x[i if a >= 0 else 1 - i] ** a
                    for x, a in zip(row.x, self.powers, strict=True)
                    if a
                ),
                start=Q(1),
            )
            b = row.x[self.base][i] if self.n else Q(0)
            return b, w

        return end(0), end(1)

    def rate(self, y, b, w):
        return y**self.k * (1 - (b / y) ** self.n) / w if self.n else y**self.k / w

    def limits(self, row, factor):
        (b, u), (d, v) = self.corners(row)
        return max(Q(0), self.rate(row.y[0] / factor, d, v)), self.rate(row.y[1] * factor, b, u)


def generate(problem):
    units = problem.units
    bases = [j for j, d in enumerate(units[:-1]) if d == units[-1]]
    out = []
    for a in powers(len(units) - 1, problem.order):
        for k in range(1, problem.kmax + 1):
            dim = tuple(
                k * col[-1] - sum(e * v for e, v in zip(a, col[:-1], strict=True))
                for col in zip(*units, strict=True)
            )
            if problem.coefficient is not None and dim != problem.coefficient:
                continue
            if gcd(k, *a) == 1:
                out.append(Law(k, 0, None, a, dim))
            for j in bases:
                if a[j] >= 0:
                    out.extend(Law(k, n, j, a, dim) for n in range(1, problem.nmax + 1))
            require(len(out) <= 2048, "Более 2048 законов. Уменьшите границы поиска")
    require(out, "Нет законов с такими размерностями и границами")
    return sorted(out, key=lambda l: (l.complexity, l.k, l.n, l.base, l.powers))


def common(bands):
    lo = max(range(len(bands)), key=lambda i: bands[i][0])
    hi = min(range(len(bands)), key=lambda i: bands[i][1])
    return bands[lo][0], bands[hi][1], lo, hi


def consensus(bands):
    """Maximum number of closed intervals hit by one C. Empty bands are skipped."""
    events = {}
    for l, h in bands:
        if l <= h:
            events.setdefault(l, [0, 0])[0] += 1
            events.setdefault(h, [0, 0])[1] += 1
    count = best = 0
    witness = None
    for c, (starts, ends) in sorted(events.items()):
        count += starts
        if count > best:
            best, witness = count, c
        count -= ends
    return best, witness
