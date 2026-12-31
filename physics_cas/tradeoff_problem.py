"""Homogeneous rational bounds at fixed total weight and last coordinate."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, gcd

import sympy as sp

from .ceiling import check
from .ceiling import parse as read_form
from .rescale import rat


def terms(expr, axes):
    return {m: Q(v) for m, v in sp.Poly(expr, *axes, domain=sp.QQ).terms() if v}


def polynomial(f, axes):
    return sp.Poly.from_dict(dict(f), *axes, domain=sp.QQ).as_expr()


def rows(f):
    return [[str(c), *m] for m, c in sorted(f.items(), reverse=True) if c]


def unpack(data):
    return {tuple(m): Q(c) for c, *m in data}


def model():
    h, p, z, e = sp.symbols("h p z e")
    axes = (h, p, z, e)
    J = 4 * z - h + p
    A = h + p + z + 43 * e / 2
    K = h + 2 * p + 4 * z + 78 * e
    return {
        "mode": "form",
        "axes": ["H", "P", "z", "E"],
        "weights": [1, 2, 2, 48],
        "direction": "max",
        "order": 1,
        "numerator": rows(terms(A * J, axes)),
        "denominator": rows(terms(K**2 - (z + 20 * e) * J, axes)),
    }


def partitions(n, k):
    """All n-component vectors of nonnegative integers summing to k."""
    if n == 1:
        yield (k,)
        return
    for i in range(k, -1, -1):
        for tail in partitions(n - 1, k - i):
            yield (i, *tail)


def directions(n, order):
    for total in range(1, order + 1):
        for ray in partitions(n, total):
            if gcd(*ray) == 1:
                yield ray


def derivative_test(pair, d):
    # Compare two independent points. Dividing out their sector determinant
    # keeps both boundary faces and includes the limit of coincident points.
    s, e, t, f = sp.symbols("s e t f")
    a, b = [polynomial(g, (s, e)) for g in pair]
    c, h = [polynomial(g, (t, f)) for g in pair]
    poly = sp.Poly(a * h - b * c, s, e, t, f, domain=sp.QQ)
    q = poly.exquo(sp.Poly(s * f - e * t, s, e, t, f, domain=sp.QQ))
    check(q.is_zero or q.total_degree() == 2 * d - 2)
    return {m: Q(c) for m, c in q.terms() if c}


@dataclass(frozen=True)
class Problem:
    axes: tuple
    weights: tuple
    direction: str
    pair: tuple
    degree: int
    order: int
    limits: tuple

    @property
    def n(self):
        return len(self.axes)

    @property
    def sign(self):
        return 1 if self.direction == "max" else -1

    def coeff(self, ray):
        # If S=sum w_i*x_i over i<n, use x_i=c_i*S at fixed S and E.
        return tuple(Q(v, sum(ray)) / w for v, w in zip(ray, self.weights[:-1], strict=True))

    def section(self, ray):
        def restrict(f):
            y = {}
            for m, v in f.items():
                for k, c in zip(m[:-1], self.coeff(ray), strict=True):
                    v *= c**k
                key = (self.degree - m[-1], m[-1])
                y[key] = y.get(key, 0) + v
            return {m: c for m, c in y.items() if c}

        return tuple(restrict(f) for f in self.pair)

    def compare(self, section):
        x = sp.symbols(f"x0:{self.n}")
        u = sum(t * w for t, w in zip(x[:-1], self.weights[:-1], strict=True))
        a, b = [polynomial(f, x) for f in self.pair]
        t, v = sp.symbols("s e")
        c, d = [polynomial(f, (t, v)).subs({t: u, v: x[-1]}) for f in section]
        if sp.expand(b - d) == 0:
            return terms(self.sign * (c - a), x), self.degree
        return terms(self.sign * (b * c - a * d), x), 2 * self.degree

    def curve(self, section):
        # Use rho=E/D, D=S+w_last*E. Evaluate at D=1.
        x = sp.Symbol("r")
        return [
            [
                str(
                    sp.expand(
                        sum(c * (1 - self.weights[-1] * x) ** i * x**j for (i, j), c in f.items())
                    ).coeff(x, k)
                )
                for k in range(self.degree + 1)
            ]
            for f in section
        ]


def parse(raw):
    check(type(raw) is dict)
    if raw.get("mode") == "model":
        check(raw.keys() == {"mode"})
        raw = model()
    base = {"mode", "axes", "weights", "numerator", "denominator", "direction"}
    check(raw.keys() - {"depth", "fan", "budget", "order"} == base and raw["mode"] == "form")
    data = [
        read_form({"mode": "form", "axes": raw["axes"], "goal": "nonnegative", "terms": raw[k]})
        for k in ("numerator", "denominator")
    ]
    names, _, d, *_ = data[0]
    n = len(names)
    check(
        2 <= n <= 6 and 1 <= d <= 4 and d == data[1][2] and comb(n + 2 * d - 1, 2 * d) <= 140,
        "Нужны две формы одной степени от 1 до 4 и до 140 возможных мономов в произведении",
    )
    check(type(raw["weights"]) is list and len(raw["weights"]) == n)
    weights = tuple(map(rat, raw["weights"]))
    check(min(weights) > 0 and raw["direction"] in ("max", "min"))
    opts = []
    for k, v, lo, hi in (
        ("order", 3, 1, 12),
        ("depth", 3, 0, 6),
        ("fan", 6, 1, 12),
        ("budget", 420, 0, 4000),
    ):
        z = raw.get(k, v)
        check(type(z) is int and lo <= z <= hi, f"Неверный предел {k}")
        opts.append(z)
    check(
        comb(n - 1 + opts[0], n - 1) <= 257,
        "Задайте меньший порядок сетки. Максимум 256 направлений",
    )
    return Problem(
        tuple(names),
        weights,
        raw["direction"],
        (data[0][1], data[1][1]),
        d,
        opts[0],
        tuple(opts[1:]),
    )
