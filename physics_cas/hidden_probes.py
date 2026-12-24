"""Identify the hidden coefficients with directional nonlinear measurements."""

import sympy as sp

from .causality_symbol import check, strings
from .uplift_system import Equation, contradiction, dot, linear, number


def components(space, raw):
    check(isinstance(raw, dict) and set(raw) <= set(space.order))
    return tuple(number(raw.get(k, "0")) for k in space.order)


def witness(poly, n, step=sp.S.One):
    """Find a small nonzero evaluation without enumerating a Cartesian grid."""
    values = []
    for i in range(n):
        degree = poly.degree(0)
        for j in range(degree + 1):
            k = (-1 if j % 2 == 0 else 1) * ((j + 1) // 2)
            k *= step
            v = poly.evaluate(0, k)
            if v:
                values.append(k)
                poly = v
                break
        check(len(values) == i + 1)
    return tuple(values)


def design(space, answer, basis, step=sp.S.One):
    """Return independent evaluations and directions invisible to all of them."""
    size = len(space.modes)
    free = list(basis)
    probes = []
    for order in sorted({k for col in space.coefficients for k in col}):
        while free:
            poly = None
            for v in free:
                poly = sum(
                    space.coefficients[i][order] * w
                    for i, w in enumerate(v)
                    if w and order in space.coefficients[i]
                )
                if poly:
                    break
            if not poly:
                break
            x = witness(poly, len(space.order), step)
            row = space.row(x, order)
            coeff = [dot(row, k) for k in free]
            h = next(i for i, c in enumerate(coeff) if c)
            probes.append(
                {
                    "point": {k: str(c) for k, c in zip(space.order, x, strict=True) if c},
                    "order": order,
                    "weights": strings(row),
                    "offset": str(dot(answer, row)),
                }
            )
            pivot = free[h]
            free = [
                tuple(k[j] - coeff[i] / coeff[h] * pivot[j] for j in range(size)) if coeff[i] else k
                for i, k in enumerate(free)
                if i != h
            ]
    return probes, free


def plans(space, answer, basis):
    probes, free = design(space, answer, basis)
    check(not free and len(probes) == len(basis))
    return probes


def infer(space, inputs):
    n = len(space.modes)
    rows = []
    if "fixed" in inputs:
        fixed = inputs["fixed"]
        check(isinstance(fixed, dict) and fixed)
        for k in sorted(fixed):
            check(k in tuple(str(j) for j in range(n)))
            rows.append(Equation("fixed." + k, tuple(sp.eye(n)[int(k), :]), number(fixed[k])))
    raw = inputs.get("readings", [])
    check(isinstance(raw, list) and len(raw) <= 256)
    for i, item in enumerate(raw):
        check(
            isinstance(item, dict)
            and {"order", "point", "value"} <= set(item) <= {"order", "point", "value", "degree"}
        )
        d = item["order"]
        check(type(d) is int and d in (4, 6, 8, 10))
        degree = item.get("degree")
        if "degree" in item:
            check(type(degree) is int and degree in (4, 6, 8, 10) and d <= degree)
        row = space.row(components(space, item["point"]), d, degree)
        rows.append(Equation(str(i), row, number(item["value"])))
    if rows:
        particular, basis = linear(rows)
        if particular is None:
            return (
                {
                    "status": "conflict",
                    "weights": {rows[int(i)].kind: w for i, w in contradiction(rows).items()},
                },
                rows,
                None,
                None,
            )
    else:
        particular = (sp.S.Zero,) * n
        basis = [tuple(row) for row in sp.eye(n).tolist()]
    data = {
        "status": "family" if basis else "identified",
        "offset": strings(particular),
        "kernel": [strings(row) for row in basis],
        "deformation": str(space.density(particular)),
        "plan": plans(space, particular, basis),
    }
    return data, rows, particular, basis
