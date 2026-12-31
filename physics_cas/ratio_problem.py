"""Compile strict homogeneous tests of a ratio into polynomial signs."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import comb

import sympy as sp

from .ceiling import check
from .ceiling import parse as read_form
from .ceiling_cones import value
from .ratio_cones import vertices
from .rescale import rat


@dataclass(frozen=True)
class Problem:
    axes: tuple
    floor: Q
    prices: tuple
    forms: tuple
    degree: int
    depth: int
    order: int
    budget: int
    start: Q
    step: Q
    steps: int

    @property
    def size(self):
        return len(self.axes)

    def score(self, pt):
        return sum(a * x for a, x in zip(self.prices, pt, strict=True))

    def pull(self, n):
        # The last coordinate is E in the raw form, slack in the transformed one.
        coef = [v / (n - self.floor) for v in (*self.prices, Q(1))]
        powers = [{(0,) * self.size: Q(1)}]
        for _ in range(self.degree):
            terms = {}
            for m, v in powers[-1].items():
                for j, k in enumerate(coef):
                    a = list(m)
                    a[j] += 1
                    key = tuple(a)
                    terms[key] = terms.get(key, 0) + k * v
            powers.append(terms)

        def expand(f):
            out = {}
            for m, v in f.items():
                for ex, u in powers[m[-1]].items():
                    key = tuple(x + y for x, y in zip(m[:-1] + (0,), ex, strict=True))
                    out[key] = out.get(key, 0) + u * v
            return {m: c for m, c in out.items() if c}

        return tuple(expand(f) for f in self.forms)

    def witness(self, n, point):
        e = (self.score(point[:-1]) + point[-1]) / (n - self.floor)
        check(e > 0)
        out = [value(f, (*point[:-1], e)) for f in self.forms]
        check(all(c < 0 for c in out))
        return {
            "at": list(point[:-1]) + [str(e)],
            "values": list(map(str, out)),
            "ratio": str(self.floor + self.score(point[:-1]) / e),
        }

    def path(self, n, tree):
        # Include the centres of coordinate faces as well as rays from the proof.
        candidates = vertices(tree, self.size)
        candidates.update((*p, 0) for p in product((0, 1), repeat=self.size - 1) if any(p))
        for pt in sorted(candidates):
            if pt[-1]:
                continue
            e = self.score(pt[:-1]) / (n - self.floor)
            p = pt[:-1] + (e,)
            if max(value(f, p) for f in self.forms) != 0:
                continue
            curves = []
            for f in self.forms:
                a = [Q(0)] * (self.degree + 1)
                for m, v in f.items():
                    term = value({m: v}, p)
                    for j in range(self.degree - m[-1] + 1):
                        a[j] += comb(self.degree - m[-1], j) * term
                curves.append(a)
            if all(min(a) < 0 and max(a) <= 0 for a in curves):
                return {
                    "vertex": list(pt[:-1]),
                    "energy": str(e),
                    "curves": [list(map(str, a)) for a in curves],
                }
        return None


def model():
    h, p, z, e = sp.symbols("H P z E")
    q = h + p
    c = 21 * e + z
    a = q + c + e / 2
    gap = c + 7 * e - h
    k = p + q + 4 * c - 6 * e
    j = 4 * z - 2 * h + q
    b = 2 * p + c + 15 * e / 2
    total = 3 * p + 3 * h / 2 + 2 * c + 9 * e / 2
    cap = a * a + b * (2 * total - b) - (2 * q + c + 2 * e) * gap
    f = gap * k * k - cap * j
    g = f + ((p + q) ** 2 - 6 * gap * (p + q)) * j
    return tuple({m: Q(v) for m, v in sp.Poly(poly, h, p, z, e).terms() if v} for poly in (f, g))


def parse(s):
    check(type(s) is dict and s.get("mode") in ("model", "form"))
    options = {"depth", "order", "budget"}
    base = {"mode", "bounds", "step"}
    controls = []
    for name, default, lo, hi in (
        ("depth", 5, 0, 7),
        ("order", 6, 1, 14),
        ("budget", 1200, 0, 5000),
    ):
        x = s.get(name, default)
        check(type(x) is int and lo <= x <= hi, f"Неверный параметр {name}")
        controls.append(x)
    if s["mode"] == "model":
        check(s.keys() - options == base)
        axes = ("H", "P", "z", "E")
        floor = Q(48)
        prices = tuple(map(Q, (1, 2, 2)))
        pair = model()
        d = 3
    else:
        check(s.keys() - options == base | {"axes", "floor", "prices", "forms"})
        floor = rat(s["floor"])
        check(type(s["forms"]) is list and 1 <= len(s["forms"]) <= 2)
        data = [
            read_form({"mode": "form", "axes": s["axes"], "terms": rows, "goal": "nonnegative"})
            for rows in s["forms"]
        ]
        axes = tuple(data[0][0])
        d = data[0][2]
        check(
            2 <= len(axes) <= 6
            and all(row[2] == d for row in data)
            and d <= 6
            and comb(len(axes) + d - 1, d) <= 80,
            "Нужны формы одной степени, от 1 до 6, до 80 мономов",
        )
        check(type(s["prices"]) is list and len(s["prices"]) == len(axes) - 1)
        prices = tuple(map(rat, s["prices"]))
        check(min(prices) > 0, "Цены должны быть строго положительны")
        pair = (data[0][1], data[-1][1])
    check(type(s["bounds"]) is list and len(s["bounds"]) == 2)
    low, high = map(rat, s["bounds"])
    step = rat(s["step"])
    check(floor < low <= high and step > 0, "Обе границы должны превышать базовое значение")
    span = (high - low) / step
    check(
        span.denominator == 1 and span <= 10**7,
        "Длина диапазона должна быть кратна шагу, до 10⁷ шагов",
    )
    return Problem(axes, floor, prices, pair, d, *controls, low, step, int(span))
