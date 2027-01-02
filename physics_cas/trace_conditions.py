"""Restrict an implicit algebraic observation by the conservation equation."""

from dataclasses import dataclass
from functools import lru_cache

import sympy as sp

from .copy_algebra import check
from .trace_projection import VALUE, both, primitive


def bezout(f, g, t, k=None):
    """Clear all auxiliary rational function denominators in a Bezout identity."""
    field = sp.QQ if k is None else sp.QQ.frac_field(k)
    a, b, d = sp.gcdex(sp.Poly(f, t, domain=field), sp.Poly(g, t, domain=field))
    check(d.is_one, "Не получено тождество Безу")
    x, y = sp.cancel(a.as_expr()), sp.cancel(b.as_expr())
    common = sp.lcm(sp.denom(x), sp.denom(y))
    r, x, y = primitive(
        [common, sp.cancel(x * common), sp.cancel(y * common)], (t,) if k is None else (k, t)
    )
    check(r != 0 and sp.expand(f * x + g * y - r) == 0)
    return r, x, y


def scalar_factors(f, k):
    c, rows = sp.factor_list(f, k)
    check(c != 0)
    return tuple((a, int(n)) for a, n in rows)


@dataclass(frozen=True)
class Condition:
    polynomial: sp.Expr
    kind: str
    # guard = poly * witness, or witness = (r,x,y) with poly*x + speed*y = r.
    witness: object


def scalar(p, m):
    k = m.phase
    if sp.rem(m.guard, p, k) == 0:
        return Condition(p, "guard", sp.div(m.guard, p, k)[0])
    if sp.rem(m.speed, p, k) == 0:
        return Condition(p, "stationary", sp.div(m.speed, p, k)[0])
    return Condition(p, "regular", bezout(p, m.speed, k))


@dataclass(frozen=True)
class Branch:
    polynomial: sp.Expr
    multiplicity: int
    derivative: sp.Expr
    certificate: tuple
    kind: str


def branch(m, f, n):
    k, y = m.phase, VALUE
    d = sp.expand(m.speed * f.diff(k) - m.growth * y * f.diff(y))
    # Irreducibility is useful for search only. Every exclusion is backed by
    # a checked polynomial identity, even if the factorizer were incomplete.
    q, r = sp.div(d, f, y, k, domain=sp.QQ)
    if r == 0:
        check(sp.expand(d - q * f) == 0)
        return Branch(f, n, d, (q,), "survives")
    return Branch(f, n, d, bezout(f, d, y, k), "removed")


@dataclass(frozen=True)
class Model:
    m: object
    flux: object
    observable: object
    status: str
    mode: str
    conditions: tuple = ()
    index: int | None = None
    branches: tuple = ()
    content: object = None

    @property
    def exceptional(self):
        return sp.prod(
            (p.polynomial for p in self.conditions if p.kind == "stationary"), start=sp.S.One
        )

    @property
    def survives(self):
        return sp.prod(
            (p.polynomial for p in self.branches if p.kind == "survives"), start=sp.S.One
        )


@lru_cache(maxsize=64)
def analyze(m):
    flux, obs = both(m)
    k, y = m.phase, VALUE
    conditions = {}

    def add(e):
        for x, _ in scalar_factors(e, k):
            if x not in conditions:
                conditions[x] = scalar(x, m)

    def complete(mode, **kwargs):
        t = Model(m, flux, obs, "", mode, tuple(conditions.values()), **kwargs)
        if t.survives == 1:
            status = "excluded" if t.exceptional == 1 else "exceptional"
        else:
            status = "restricted" if any(p.kind == "removed" for p in t.branches) else "open"
        return Model(m, flux, obs, status, mode, t.conditions, **kwargs)

    for name, p in (("flux", flux), ("observable", obs)):
        if p.answer and not p.answer.polynomial.has(y):
            add(p.answer.polynomial)
            return complete(name)
    if not (flux.answer and obs.answer):
        return Model(m, flux, obs, "unresolved", "limit")

    # The flux is algebraic over constants of the transverse derivative.
    # It suffices that one coefficient is nonzero. Prefer a coefficient
    # with few stationary exceptions and few other checks.
    def cost(row):
        i, coef = row
        factors = scalar_factors(coef, k)
        n = sum(sp.rem(m.speed, x, k) == 0 and sp.rem(m.guard, x, k) != 0 for x, _ in factors)
        return n, len(factors), len(str(coef)), -i

    table = sp.Poly(flux.answer.polynomial, y).as_dict()
    idx, coeff = min(((i, v) for (i,), v in table.items()), key=cost)
    add(coeff)
    scale, factors = sp.factor_list(obs.answer.polynomial, y, k)
    content = sp.sympify(scale)
    branches = []
    for f, n in factors:
        if not f.has(y):
            content *= f**n
            continue
        b = branch(m, f, int(n))
        if b.kind == "removed":
            add(b.certificate[0])
        branches.append(b)
    add(content)
    check(
        branches
        and sp.expand(
            content * sp.prod(q.polynomial**q.multiplicity for q in branches)
            - obs.answer.polynomial
        )
        == 0
    )
    return complete("trace", index=idx, branches=tuple(branches), content=sp.expand(content))
