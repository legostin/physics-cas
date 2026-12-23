"""Recover symmetric polynomial two-field operators by factoring the spectral gap."""

from dataclasses import dataclass
from itertools import product
from math import prod

import sympy as sp

from .bridge_models import num
from .expressions import Expressions, symbols


def check(ok, message="Проверьте входные данные channels"):
    if not ok:
        raise ValueError(message)


def show(p):
    return str(sp.factor(p))


def absolute(f):
    """Sufficient tests over C, after irreducible factorization over Q(i)."""
    # A primitive linear form in one variable is absolutely irreducible.
    # Coprimality of its two coefficients survives field extension.
    if 1 in f.degree_list():
        return "linear"
    if f.total_degree() == 2:
        y = sp.Dummy("homogeneous")
        form = f.homogenize(y)
        if sp.hessian(form.as_expr(), form.gens).rank() >= 3:
            return "quadric"
    return "unknown"


def at(coords, point):
    check(isinstance(point, list) and len(point) == len(coords))
    return dict(zip(coords, (sp.Rational(num(v)) for v in point), strict=True))


@dataclass(frozen=True)
class Model:
    mean: sp.Expr
    diagonal: sp.Expr
    coupling: sp.Expr

    def report(self, axis):
        v, b = self.diagonal, self.coupling
        result = {"first": show(self.mean + v), "second": show(self.mean - v), "coupling": show(b)}
        if axis is not None:
            rotation = sp.expand(v * b.diff(axis) - b * v.diff(axis))
            result.update(rotation=show(rotation), fixed_basis=rotation == 0)
        return result


def decompose(gap, coords, anchor):
    value = gap.subs(anchor)
    check(
        value > 0 and sp.sqrt(value).is_Rational,
        "В точке калибровки нужен ненулевой рациональный разрыв ветвей",
    )
    _, factors = sp.Poly(gap, *coords, extension=sp.I).factor_list()
    parts = {p.monic(): n for p, n in factors}
    descriptions = []
    base = sp.S.One
    pairs = []
    full = True
    impossible = False
    while parts:
        p = next(iter(parts))
        n = parts.pop(p)
        v = p.as_expr()
        w = sp.expand(v.conjugate())
        test = absolute(p)
        full &= test != "unknown"
        if v == w:
            impossible |= n % 2 == 1
            base *= v ** (n // 2)
        else:
            check(parts.pop(sp.Poly(w, *coords, extension=sp.I)) == n)
            pairs.append((v, w, n))
        descriptions.append(
            {"factor": str(v), "multiplicity": n, "paired": v != w, "absolute": test}
        )
    meta = {"factors": descriptions, "scope": "real" if full else "rational"}
    if impossible:
        return meta, []
    check(prod(n + 1 for _, _, n in pairs) <= 512, "Слишком много распределений множителей")
    choices = []
    for split in product(*(range(n + 1) for _, _, n in pairs)):
        mirror = tuple(n - k for k, (_, _, n) in zip(split, pairs, strict=True))
        if split > mirror:
            continue
        f = base * prod(v**j * w ** (n - j) for (v, w, n), j in zip(pairs, split, strict=True))
        # A calibration removes the constant rotation. Conjugation is the
        # arbitrary sign of the second channel, fixed here by the leading term.
        z = sp.expand(sp.cancel(sp.sqrt(value) / f.subs(anchor)) * f)
        v, b = (sp.expand(k) for k in z.as_real_imag())
        if sp.Poly(b, *coords, domain=sp.QQ).LC() < 0:
            b = -b
        check(sp.expand(v**2 + b**2 - gap) == 0 and v.subs(anchor) > 0 and b.subs(anchor) == 0)
        choices.append((v, b))
    return meta, choices


def distinguish(models, coords):
    """Choose one exact first-diagonal measurement, preserving distinctness
    after every coordinate specialization. No physical bounds are assumed."""
    entries = [m.mean + m.diagonal for m in models]
    count = len(entries)
    point = []
    for var in coords:
        degree = max(0, *(sp.degree(e, var) for e in entries))
        for i in range(1 + int(degree) * count * (count - 1) // 2):
            values = [sp.expand(e.subs(var, i)) for e in entries]
            if len(set(values)) == count:
                entries = values
                point.append(str(i))
                break
        else:
            raise ArithmeticError("Совпали разные модели при выборе калибровки")
    return {"point": point, "first": list(map(str, entries))}


def solve(spec):
    check(
        isinstance(spec, dict)
        and {"variables", "trace", "determinant", "anchor"}
        <= set(spec)
        <= {"variables", "trace", "determinant", "anchor", "axis", "calibration", "separable"}
    )
    raw = symbols(spec["variables"])
    check(1 <= len(raw) <= 6 and not set(spec["variables"]).intersection(("I", "E", "oo")))
    coords = tuple(sp.Symbol(str(v), real=True) for v in raw)
    env = Expressions(coords)
    axis = None
    if "axis" in spec:
        check(spec["axis"] in env.scope)
        axis = env.scope[spec["axis"]]
    separate = spec.get("separable", False)
    check(type(separate) is bool and (axis is not None or not separate))

    def read(k):
        v = env.parse(spec[k])
        check(not env.nonzero and v.is_polynomial(*coords))
        p = sp.Poly(v, *coords, domain=sp.QQ)
        check(p.total_degree() <= 28 and len(p.terms()) <= 500)
        return p.as_expr()

    mean = read("trace") / 2
    det = read("determinant")
    gap = sp.expand(mean**2 - det)
    anchor = at(coords, spec["anchor"])
    meta, choices = decompose(gap, coords, anchor)
    calibration = spec.get("calibration", [])
    check(isinstance(calibration, list) and len(calibration) <= 64)
    probes = []
    for row in calibration:
        check(isinstance(row, dict) and set(row) == {"point", "first"})
        probes.append((at(coords, row["point"]), sp.Rational(num(row["first"]))))
    models = []
    results = []
    for v, b in choices:
        m = Model(mean, v, b)
        data = m.report(axis)
        if separate and not data["fixed_basis"]:
            continue
        if any((mean + v).subs(point) != value for point, value in probes):
            continue
        models.append(m)
        results.append(data)
    n = len(models)
    if n > 1:
        meta["distinguish"] = distinguish(models, coords)
    status = "unique" if n == 1 else "ambiguous" if n else "excluded"
    if meta["scope"] != "real" and n <= 1:
        status = "partial" if n else "unresolved"
    return (
        {
            **meta,
            "mean": show(mean),
            "gap_squared": show(gap),
            "before": len(choices),
            "count": n,
            "status": status,
            "models": results,
        },
        models,
        coords,
    )
