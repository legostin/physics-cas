"""Coordinate matching, channel projections and exact recovery from total powers."""

from math import gcd, lcm

import sympy as sp

from .bridge_models import num
from .channels_inverse import check, show
from .duality_maps import poly, x
from .expressions import Expressions, symbols


def number(v):
    return sp.Rational(num(v))


def scalar(v):
    if isinstance(v, str) and v.startswith("sqrt(") and v.endswith(")"):
        r = number(v[5:-1])
        check(r >= 0)
        return sp.sqrt(r)
    return number(v)


def pol(e):
    value = sp.cancel(e)
    check(value.is_polynomial(x), "Ожидались полиномиальные профили после подстановки")
    check(
        all(c.is_Rational for c in sp.Poly(value, x).all_coeffs()),
        "Профили должны быть рациональными",
    )
    return poly(value)


def profile(m, axis, coords, speed, item):
    check(
        isinstance(item, dict)
        and {"name", "point"} <= set(item) <= {"name", "point", "span", "rate", "single"}
    )
    params = item["point"]
    check(isinstance(params, dict) and set(params) == {str(c) for c in coords if c != axis})
    subs = {c: scalar(params[str(c)]) for c in coords if c != axis}
    length = number(item.get("span", "1"))
    rate = number(item.get("rate", "1"))
    single = item.get("single", False)
    check(length > 0 and rate > 0 and type(single) is bool)
    subs[axis] = length * x
    p = pol(speed.subs(subs))
    check(not p.is_zero)
    center, v, b = (sp.expand(e.subs(subs)) for e in (m.mean, m.diagonal, m.coupling))
    check(
        sp.expand(v * b.diff(x) - b * v.diff(x)) == 0, "Собственные векторы зависят от координаты"
    )
    # Orient the eigenbasis at the midpoint after stripping the speed.
    # The outer patch can be a proper subinterval of the declared span.
    v0, b0 = [sp.cancel(e / p.as_expr()).subs(x, sp.S.Half) for e in (v, b)]
    gap = sp.simplify(sp.sqrt(v0 * v0 + b0 * b0))
    check(
        gap.is_Rational and gap > 0,
        "В середине требуется положительный рациональный полуразрыв после деления на скорость",
    )
    difference = sp.cancel((v * v0 + b * b0) / gap)
    check(sp.expand(difference**2 - v**2 - b**2) == 0, "Собственные векторы зависят от координаты")
    alpha = sp.cancel((1 + v0 / gap) / 2)
    check(alpha.is_Rational and 0 <= alpha <= 1 and (not single or alpha == 1))
    profiles = [pol((center + difference) / rate**2)]
    if not single:
        profiles.append(pol((center - difference) / rate**2))
    return pol(p.as_expr() / (length * rate)), profiles, alpha


def canonical(speed, potential):
    def key(p, v):
        return (tuple(p.all_coeffs()), tuple(v.all_coeffs()))

    def flip(p):
        return pol(p.as_expr().subs(x, 1 - x))

    a = key(speed, potential)
    b = key(flip(speed), flip(potential))
    return (b, True) if b < a else (a, False)


def project(spec, coords, m, units):
    check(isinstance(units, dict) and set(units) == {"speed", "patches", "known"})
    axis = next((v for v in coords if str(v) == spec.get("axis")), None)
    check(axis is not None)
    env = Expressions(coords)
    speed = env.parse(units["speed"])
    check(not env.nonzero and speed.is_polynomial(*coords))
    cases = units["patches"]
    check(
        isinstance(cases, list)
        and 1 <= len(cases) <= 32
        and all(isinstance(i, dict) for i in cases)
    )
    names = [i["name"] for i in cases]
    symbols(names)
    classes = {}
    nodes = {}
    rows = {}
    for name, item in zip(names, cases, strict=True):
        p, modes, alpha = profile(m, axis, coords, speed, item)
        node = {"weight": str(alpha), "speed": show(p.as_expr())}
        ids = []
        for branch, pot in zip(("plus", "minus"), modes):
            key, flip = canonical(p, pot)
            j = classes.setdefault(key, len(classes))
            node[branch] = {"id": j, "flip": bool(flip), "potential": show(pot.as_expr())}
            ids.append(j)
        for channel, frac in zip(("a", "b")[: len(ids)], (alpha, 1 - alpha)):
            row = {}
            for j, c in zip(ids, (frac, 1 - frac)):
                row[j] = row.get(j, 0) + c
            rows[name + "." + channel] = row
        nodes[name] = node
    width = len(classes)
    matrix = {k: sp.Matrix([[row.get(i, 0) for i in range(width)]]) for k, row in rows.items()}
    return nodes, matrix


def eliminate(matrix, known):
    check(
        isinstance(known, list)
        and known
        and all(isinstance(k, str) and k in matrix for k in known)
        and len(set(known)) == len(known)
    )
    setup = sp.Matrix.vstack(*(matrix[k] for k in known))
    kernel = setup.nullspace()
    out = {}
    for name, row in matrix.items():
        if name in known:
            continue
        witness = next((v for v in kernel if (row * v)[0]), None)
        if witness is not None:
            # Both powers 1/2 ± witness are in [0,1] and give identical data.
            v = witness / (2 * max(map(abs, witness)))
            out[name] = {
                "status": "underdetermined",
                "perturbation": [str(s) for s in v],
                "difference": str(2 * (row * v)[0]),
            }
        else:
            z, free = setup.T.gauss_jordan_solve(row.T)
            coefs = z.subs(dict.fromkeys(free, 0))
            check(coefs.T * setup == row)
            out[name] = {
                "status": "predicted",
                "coefficients": {k: str(c) for k, c in zip(known, coefs, strict=True) if c},
                "gain": str(sum(map(abs, coefs))),
            }
    return out


def balance(nodes, matrix):
    """Find positive integer multiplicities leaving only the terminal plus mode."""
    names = list(nodes)
    last = nodes[names[-1]]["plus"]["id"]
    cols = [
        matrix[n + ".a"] - matrix.get(n + ".b", sp.zeros(1, len(matrix[n + ".a"]))) for n in names
    ]
    delta = sp.Matrix.vstack(*cols)
    kernel = delta.T.copy()
    kernel.row_del(last)
    basis = kernel.nullspace()
    if len(basis) != 1 or not all(z > 0 for z in basis[0]):
        return None
    v = basis[0] * lcm(*(int(z.q) for z in basis[0]))
    v = v / gcd(*map(int, v))
    leftover = (v.T * delta)[last]
    if not leftover:
        return None
    return {
        "multiplicities": dict(zip(names, map(int, v), strict=True)),
        "id": last,
        "factor": str(leftover),
    }


def forecast(spec, coords, m, units):
    nodes, matrix = project(spec, coords, m, units)
    return {
        "patches": nodes,
        "design": {k: list(map(str, row)) for k, row in matrix.items()},
        "targets": eliminate(matrix, units["known"]),
        "balance": balance(nodes, matrix),
    }
