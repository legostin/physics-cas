"""Decide local frame equivalence of regular rational scalar-tensor-Maxwell actions."""

from dataclasses import dataclass
from functools import cached_property
from math import gcd

import sympy as sp

from .curvature import phi
from .frame_distance import primitive
from .frame_ode import identify
from .frame_series import canonical, mismatch

x, t = sp.symbols("x t")
KEYS = ("curvature", "kinetic", "gauge", "energy")


@dataclass(frozen=True)
class Theory:
    dimension: int
    anchor: object
    B: object
    K: object
    Z: object
    V: object
    variable = x

    @classmethod
    def create(cls, dimension, anchor, terms):
        if type(dimension) is not int or dimension < 3:
            raise ValueError("Для преобразований нужна размерность не меньше трёх")
        anchor = sp.sympify(anchor)
        if not anchor.is_Rational:
            raise ValueError("Нужна рациональная точка привязки")
        values = []
        for f in terms:
            f = sp.cancel(sp.sympify(f).xreplace({phi: x + anchor}))
            if f.has(sp.nan, sp.zoo, sp.oo, -sp.oo) or f.free_symbols - {x}:
                raise ValueError("Нужны конечные функции одного скалярного поля")
            num, den = f.as_numer_denom()
            if den.subs(x, 0) == 0:
                raise ValueError("В точке привязки находится полюс")
            for p in (num, den):
                sp.Poly(p, x, domain=sp.QQ)
            values.append(f)
        theory = cls(dimension, anchor, *values)
        if theory.B.subs(x, 0) <= 0 or theory.metric.subs(x, 0) <= 0:
            raise ValueError("В точке привязки требуются B > 0 и J > 0")
        return theory

    @cached_property
    def metric(self):
        d = self.dimension
        return sp.cancel(
            self.K / self.B + sp.Rational(d - 1, d - 2) * (self.B.diff(x) / self.B) ** 2
        )

    @property
    def channels(self):
        d = self.dimension
        return (
            ("gauge", self.Z, sp.Rational(d - 4, d - 2)),
            ("energy", self.V, sp.Rational(d, d - 2)),
        )

    @property
    def degree(self):
        d = self.dimension
        return (d - 2) // gcd(d - 2, 2)

    @cached_property
    def powers(self):
        # On a regular B > 0 branch signs of the original profiles are
        # tracked separately when this degree is even.
        return {
            key: sp.cancel(f**self.degree / self.B ** (p * self.degree))
            for key, f, p in self.channels
        }

    @cached_property
    def distance(self):
        return primitive(self.metric, x)

    @cached_property
    def differential(self):
        return {
            key: r
            for key, u in self.powers.items()
            if (r := identify(u, self.metric, self.degree, x)) is not None
        }

    def describe(self, series, maps):
        return {
            "anchor": str(self.anchor),
            "centered": {k: str(v) for k, v in zip(KEYS, (self.B, self.K, self.Z, self.V))},
            "distance_squared": str(sp.factor(self.metric)),
            "primitive": self.distance.describe(),
            "canonical_class": {
                key: (
                    "constant"
                    if not u.has(x)
                    else "algebraic"
                    if self.distance.algebraic
                    else "transcendental"
                )
                for key, u in self.powers.items()
            },
            "power": self.degree,
            "powered_profiles": {k: str(sp.factor(v)) for k, v in self.powers.items()},
            "canonical": {k: list(map(str, v)) for k, v in series.items()},
            "maps": maps,
            "differential": {k: v.describe() for k, v in self.differential.items()},
        }


def leading(f):
    """Order and signed first coefficient of a rational germ at zero."""
    if f == 0:
        return None, sp.S.Zero
    num, den = f.as_numer_denom()
    poly = sp.Poly(num, x, domain=sp.QQ)
    order = min(i for (i,) in poly.monoms())
    return order, poly.nth(order) / den.subs(x, 0)


def numerator(f):
    return sp.cancel(f).as_numer_denom()[0]


def at_base(f, slope):
    return sp.expand(f.subs({x: 0, t: slope}))


def polynomial(f):
    return sp.Poly(f, t, x, domain=sp.QQ)


@dataclass(frozen=True)
class Branch:
    sign: int
    slope: object
    status: str
    test: str
    evidence: dict
    channel: str | None = None

    def describe(self, gap):
        return {
            "orientation": self.sign,
            "slope": str(self.slope),
            "status": self.status,
            "test": self.test,
            "channel": self.channel,
            "evidence": {k: str(v) for k, v in self.evidence.items()},
            "first_difference": gap,
        }


def decide(a, b, sign):
    """Eliminate the conformal factor. Use a smooth polynomial branch in (x,t)."""
    jratio = a.metric.subs(x, 0) / b.metric.subs(x, 0)
    slope = sign * sp.sqrt(jratio)

    def reject(test, evidence, channel):
        return Branch(sign, slope, "DISTINCT", test, evidence, channel)

    # y is the centered right-hand field and t tends to dy/dx at zero.
    y = t * x
    conditions = {}
    choices = []
    for (key, av, _), (_, bv, _) in zip(a.channels, b.channels, strict=True):
        f, g = a.powers[key], b.powers[key]
        f0, g0 = f.subs(x, 0), g.subs(x, 0)
        if f0 != g0:
            return reject("value", {"left": f0, "right": g0}, key)
        m, lc = leading(sp.cancel(f - f0))
        n, rc = leading(sp.cancel(g - g0))
        if m != n:
            return reject(
                "order", {"left_order": m, "right_order": n, "left": lc, "right": rc}, key
            )
        if a.degree % 2 == 0:
            # Powers lose the sign. Use the first nonzero Taylor coefficient
            # of the unscaled numerator, since the curvature factors are positive.
            i, u = leading(av)
            j, v = leading(bv)
            if i != j:
                raise ArithmeticError("Несовместимые порядки степеней")
            if j is not None and u * v * sign**j < 0:
                return reject("sign", {"left": u, "oriented_right": v * sign**j}, key)
        if m is None:
            continue
        if sp.expand(lc - rc * slope**m) != 0:
            return reject(
                "slope", {"left": lc, "right": rc, "order": m, "squared_slope": jratio}, key
            )
        relation = numerator((f - g.subs(x, y)) / x**m)
        if at_base(relation, slope) != 0 or at_base(relation.diff(t), slope) == 0:
            raise ArithmeticError("Не удалось выделить регулярную ветвь")
        conditions[key] = relation
        choices.append((polynomial(relation).total_degree(), key))

    if not choices:
        return Branch(
            sign,
            slope,
            "EQUIVALENT",
            "quadrature",
            {key: v.subs(x, 0) for key, v in a.powers.items()}
            | {"metric_scale_power": sp.factor(a.B / b.B.subs(x, y))},
        )

    _, key = min(choices)
    # The base point is simple, hence lies on exactly one rational
    # irreducible factor, even when the initial slope is irrational.
    factors = sp.factor_list(conditions[key], t, x)[1]
    through = [f for f, _ in factors if at_base(f, slope) == 0]
    if len(through) != 1:
        raise ArithmeticError("Неоднозначная локальная ветвь")
    R = through[0]
    rt, rx = R.diff(t), R.diff(x)
    if at_base(rt, slope) == 0:
        raise ArithmeticError("Вырожденная производная ветви")
    # R(x,t(x))=0 implies y'=(t R_t - x R_x)/R_t.
    conditions["kinetic"] = numerator(
        a.metric * rt**2 - b.metric.subs(x, y) * (t * rt - x * rx) ** 2
    )
    proof = {"branch": R, "partial": rt}
    for name, p in conditions.items():
        q, rem = polynomial(p).div(polynomial(R))
        proof[name] = p
        proof[name + "_quotient"] = q.as_expr()
        if not rem.is_zero:
            proof["remainder"] = rem.as_expr()
            return reject("incompatible", proof, name)
    if polynomial(R).degree(t) == 1:
        proof["right_field"] = sp.factor(b.anchor - x * R.subs(t, 0) / rt)
    else:
        proof["right_field"] = b.anchor + x * t
    proof["metric_scale_power"] = sp.factor(a.B / b.B.subs(x, y))
    return Branch(sign, slope, "EQUIVALENT", "algebraic", proof, key)


@dataclass(frozen=True)
class Result:
    report: dict
    branches: tuple


def match(a, b, order=8):
    if a.dimension != b.dimension:
        raise ValueError("Нужны действия одной размерности")
    if type(order) is not int or not 1 <= order <= 16:
        raise ValueError("Порядок вывода ряда от 1 до 16")
    (left, lmaps), (right, rmaps) = canonical(a, order), canonical(b, order)
    branches = tuple(decide(a, b, s) for s in (1, -1))
    reports = []
    for branch in branches:
        gap = mismatch(left, right, branch.sign, a.degree)
        if branch.status == "EQUIVALENT" and gap:
            raise ArithmeticError("Явное преобразование противоречит ряду")
        reports.append(branch.describe(gap))
    return Result(
        {
            "dimension": a.dimension,
            "left": a.describe(left, lmaps),
            "right": b.describe(right, rmaps),
            "branches": reports,
            "status": "EQUIVALENT"
            if any(b.status == "EQUIVALENT" for b in branches)
            else "DISTINCT",
        },
        branches,
    )
