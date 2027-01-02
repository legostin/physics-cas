"""Polynomial projections over the rational function field of a single phase."""

from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from math import comb, gcd, lcm

import sympy as sp

from .copy_algebra import check
from .expressions import Expressions, symbols
from .jet_span import insert, quotient, shift
from .prolong_model import bounded_expand, polynomial

VALUE = sp.Symbol("value")


@dataclass(frozen=True)
class Input:
    phase: sp.Symbol
    hidden: tuple
    names: tuple
    equations: tuple
    flux: sp.Expr
    observable: sp.Expr
    speed: sp.Expr
    growth: sp.Expr
    guard: sp.Expr
    power: int
    degree: int
    order: int


@dataclass(frozen=True)
class Relation:
    polynomial: sp.Expr
    multipliers: tuple


@dataclass(frozen=True)
class Projection:
    monomials: int
    rows: int
    rank: int
    tested: int
    answer: Relation | None


def parse(data):
    required = {"phase", "hidden", "speed", "growth", "flux", "observable", "equations"}
    check(
        type(data) is dict
        and required <= data.keys() <= required | {"guard", "power", "degree", "order"},
        "Проверьте входные параметры trace",
    )
    hidden = symbols(data["hidden"])
    check(1 <= len(hidden) <= 6, "Укажите от одной до шести скрытых величин")
    (k,) = symbols([data["phase"]])
    local = Expressions([k])
    parser = Expressions([k, *hidden])
    check(VALUE not in (k, *hidden), "Имя value зарезервировано")
    speed, growth, guard = [
        polynomial(s, local) for s in (data["speed"], data["growth"], data.get("guard", "1"))
    ]
    check(guard != 0, "Область пуста")
    eqs = data["equations"]
    check(type(eqs) is dict and len(eqs) <= 12, "Не более двенадцати уравнений")
    symbols(list(eqs))
    names = tuple(sorted(eqs))
    rows = tuple(polynomial(eqs[x], parser) for x in names)
    check(all(x != 0 for x in rows), "Уберите нулевое уравнение")
    flux = polynomial(data["flux"], parser)
    obs = polynomial(data["observable"], parser)
    power, degree, order = (data.get(n, d) for n, d in (("power", 1), ("degree", 4), ("order", 2)))
    check(
        all(type(x) is int for x in (power, degree, order))
        and 1 <= power <= 8
        and 1 <= degree <= 6
        and 1 <= order <= 4,
        "Требуются power от 1 до 8, degree от 1 до 6 и order от 1 до 4",
    )
    check(comb(degree + len(hidden), len(hidden)) <= 500, "Снизьте степень или число неизвестных")
    for expr in (*rows, flux, obs, speed, growth, guard):
        check(
            len(sp.Add.make_args(expr)) <= 80 and sp.degree(expr, k) <= 12,
            "Превышен размер многочлена",
        )
    return Input(k, hidden, names, rows, flux, obs, speed, growth, guard, power, degree, order)


def monomial(xs, m):
    return sp.prod(x**j for x, j in zip(xs, m, strict=True))


def primitive(seq, xs):
    """Apply a common rational multiplier, without discarding a phase factor."""
    ps = [sp.Poly(e, *xs, domain=sp.QQ) for e in seq]
    den = lcm(*(int(c.q) for p in ps for c in p.coeffs()))
    content = gcd(*(int(den * c) for p in ps for c in p.coeffs()))
    check(content > 0)
    factor = sp.Rational(den, content)
    if ps[0].LC() < 0:
        factor = -factor
    return tuple(sp.expand(p.as_expr() * factor) for p in ps)


def unpack(track, phase, hidden, equations, question):
    """Multiply every coefficient by the LCM of the collected denominators."""
    denominator = sp.Poly(1, phase, domain=sp.QQ)
    for val in track.values():
        denominator = denominator.lcm(sp.Poly(val.denom.as_expr(), phase, domain=sp.QQ))
        check(denominator.degree() <= 80, "Слишком высокая степень устранения")
    ans = sp.S.Zero
    mult = [sp.S.Zero] * len(equations)
    for (index, m), val in sorted(track.items()):
        top = sp.Poly(val.numer.as_expr(), phase, domain=sp.QQ)
        bot = sp.Poly(val.denom.as_expr(), phase, domain=sp.QQ)
        coef = (denominator.exquo(bot) * top).as_expr()
        if index < 0:
            ans += coef * VALUE ** (-1 - index)
        else:
            mult[index] -= coef * monomial(hidden, m)
    p, *q = primitive([ans, *mult], (VALUE, phase, *hidden))
    check(sum(len(sp.Add.make_args(e)) for e in (p, *q)) <= 2200, "Сертификат слишком велик")
    lhs = p.subs(VALUE, question)
    rhs = sum(a * b for a, b in zip(q, equations, strict=True))
    check(sp.expand(lhs - rhs) == 0 and p != 0, "Не совпадает подстановка в исходные уравнения")
    return Relation(p, tuple(q))


@lru_cache(maxsize=96)
def project(phase, hidden, equations, question, degree, order):
    """Eliminate on the connected support, keeping exact multiplier provenance."""
    domain = sp.QQ.frac_field(phase)

    def row(expr):
        return sp.Poly(expr, *hidden, domain=domain).rep.to_dict()

    eq = [row(e) for e in equations]
    q = [row(sp.S.One)]
    for i in range(1, order + 1):
        if i * max(map(sum, row(question)), default=0) > degree:
            break
        q.append(row(bounded_expand(question**i)))
    # An equation multiplier can only help if its support intersects the current
    # connected component. Deterministic iteration keeps equivalent receipts stable.
    start = {m for r in q for m in r}
    queue, seen, todo = deque(sorted(start)), set(start), set()
    index = [(i, m, degree - max(map(sum, r))) for i, r in enumerate(eq) for m in sorted(r)]
    while queue:
        a = queue.popleft()
        for i, b, cap in index:
            s = quotient(a, b)
            if s is None or sum(s) > cap or (i, s) in todo:
                continue
            todo.add((i, s))
            check(len(todo) <= 1200, "Слишком много строк исключения")
            for m in sorted(eq[i]):
                t = shift(m, s)
                if t not in seen:
                    seen.add(t)
                    queue.append(t)
    tab = {}
    for i, m in sorted(todo, key=lambda t: (sum(t[1]), *t)):
        insert(tab, {shift(s, m): a for s, a in eq[i].items()}, {(i, m): domain.one})
    rank = len(tab)
    answer = None
    for i, r in enumerate(q):
        track = insert(tab, r.copy(), {(-1 - i, (0,) * len(hidden)): domain.one})
        if track is not None:
            answer = unpack(track, phase, hidden, equations, question)
            break
    return Projection(len(seen), len(todo), rank, i, answer)


def both(m):
    return tuple(
        project(m.phase, m.hidden, m.equations, q, m.degree, m.order)
        for q in (m.flux, m.observable)
    )
