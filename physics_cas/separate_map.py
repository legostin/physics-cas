"""Rational maps, exact logarithmic derivatives and polynomial obstructions."""

from dataclasses import dataclass

import sympy as sp

from .copy_algebra import check
from .expressions import Expressions, symbols
from .prolong_model import bounded_expand
from .rescale import rat


def poly(x):
    """Keep the generated chart and proof tasks small."""
    e = bounded_expand(x)
    check(len(sp.Add.make_args(e)) <= 384, "Слишком много мономов в преобразовании")
    return e


def pair(expr):
    check(not expr.has(sp.zoo, sp.nan, sp.oo, -sp.oo), "Неопределённая дробь")
    num, den = map(poly, expr.as_numer_denom())
    check(den != 0, "Нулевой знаменатель")
    return tuple(map(poly, sp.cancel(num / den).as_numer_denom()))


@dataclass(frozen=True)
class Fraction:
    num: sp.Expr
    den: sp.Expr
    scale: sp.Expr

    def value(self):
        return self.num / self.den


def reduce(num, den):
    """Keep both cancellation identities, including the zero-numerator case."""
    num, den = poly(num), poly(den)
    check(den != 0, "Нулевой знаменатель при исключении")
    a, b = pair(num / den)
    c = poly(sp.cancel(den / b))
    check(poly(c * a - num) == 0 and poly(c * b - den) == 0)
    return Fraction(a, b, c)


@dataclass(frozen=True)
class Jet:
    num: sp.Expr
    den: sp.Expr
    a: sp.Expr
    b: sp.Expr

    def value(self):
        return self.num / self.den


def jet(value, axes):
    n, d = pair(value)
    a, b = (poly(n.diff(x) * d - n * d.diff(x)) for x in axes)
    return Jet(n, d, a, b)


@dataclass(frozen=True)
class Term:
    label: str
    mode: str
    expr: Jet
    slope: Fraction
    derivative: Jet
    response: Fraction


@dataclass(frozen=True)
class Map:
    axes: tuple
    params: tuple
    inputs: tuple
    guards: tuple
    p: Jet
    q: Jet
    jac: sp.Expr
    terms: tuple
    denominator: sp.Expr
    columns: tuple
    rows: dict


def read(data):
    keys = {"latent", "profiles"}
    kinds = ("additive", "logarithmic")
    check(
        type(data) is dict
        and keys <= data.keys() <= keys | {"parameters", "fix", "degree", *kinds},
        "Нужны latent, profiles, additive и/или logarithmic",
    )
    axes = symbols(data["latent"])
    params = symbols(data.get("parameters", []))
    check(len(axes) == 2 and len(params) <= 8, "Укажите две переменные и до восьми параметров")
    parser = Expressions(axes + params)
    fix = data.get("fix", {})
    check(type(fix) is dict and fix.keys() <= set(map(str, params)), "Неизвестный параметр")
    sub = {sp.Symbol(k): sp.Rational(rat(v)) for k, v in fix.items()}
    args = tuple(k for k in params if k not in sub)
    profiles = parser.vector(data["profiles"], 2)
    table = []
    for kind in kinds:
        tests = data.get(kind, {})
        check(type(tests) is dict)
        symbols(list(tests))
        for k, source in sorted(tests.items()):
            table.append((k, kind, parser.parse(source)))
    if "degree" in data:
        degree = data["degree"]
        check(type(degree) is int and 1 <= degree <= 3, "Выберите полную степень от 1 до 3")
        for n in range(1, degree + 1):
            for i in range(n, -1, -1):
                table.append((f"basis_{i}_{n - i}", "additive", axes[0] ** i * axes[1] ** (n - i)))
    symbols([k for k, _, _ in table])
    check(1 <= len(table) <= 12, "Нужны от одного до двенадцати испытаний")
    guards = set()
    for g in sorted(parser.nonzero, key=sp.default_sort_key):
        n, _ = pair(g.xreplace(sub))
        check(n != 0, "Нулевой знаменатель в исходной формуле")
        if n.free_symbols:
            guards.add(n)
    p, q = (jet(y.xreplace(sub), axes) for y in profiles)
    prepared = []
    for k, kind, x in table:
        f = jet(x.xreplace(sub), axes)
        if kind == "logarithmic":
            check(f.num != 0, "Для логарифмической производной нужен ненулевой выход")
            if f.num.free_symbols:
                guards.add(f.num)
        prepared.append((k, kind, f))
    return axes, args, tuple(prepared), tuple(sorted(guards, key=sp.default_sort_key)), p, q


def compile_map(data):
    axes, args, inputs, guards, p, q = read(data)
    jac = poly(p.a * q.b - p.b * q.a)
    if jac == 0:
        return Map(axes, args, inputs, guards, p, q, jac, (), sp.S.One, (), {})
    terms = []
    denominator = sp.S.One
    for label, kind, f in inputs:
        bottom = jac * f.den * (f.den if kind == "additive" else f.num)
        slope = reduce(p.den**2 * (f.a * q.b - f.b * q.a), bottom)
        h = jet(slope.value(), axes)
        check((h.num, h.den) == (slope.num, slope.den))
        response = reduce(p.a * h.b - p.b * h.a, h.den**2)
        terms.append(Term(label, kind, f, slope, h, response))
        denominator = poly(sp.lcm(denominator, response.den))
    columns = []
    for item in terms:
        ratio = poly(sp.cancel(denominator / item.response.den))
        check(poly(ratio * item.response.den - denominator) == 0)
        columns.append(poly(item.response.num * ratio))
    parts = [sp.Poly(a, *axes).as_dict() for a in columns]
    exponents = sorted(set().union(*(x.keys() for x in parts)))
    check(all(max(m) <= 48 for m in exponents), "Слишком высокая степень по скрытым координатам")
    rows = {m: [x.get(m, sp.S.Zero) for x in parts] for m in exponents}
    return Map(
        axes, args, inputs, guards, p, q, jac, tuple(terms), denominator, tuple(columns), rows
    )
