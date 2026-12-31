"""Verify an entire proof tree by independently substituting with SymPy."""

from fractions import Fraction as Q
from math import gcd

import sympy as sp

from .ceiling import check


def verify(report, n, p, d, strict, limits):
    depth, order, budget = limits
    x = sp.symbols(f"x0:{n}")
    poly = sp.Poly.from_dict(p, *x, domain=sp.QQ)
    status = report["status"]
    count = 0

    def visit(node, form, left):
        nonlocal count
        count += 1
        check(type(node) is dict)
        if node.keys() == {"leaf"}:
            check(node["leaf"] is True)
            check(all(c >= 0 for c in form.coeffs()), "Обнаружен отрицательный коэффициент")
            if strict:
                check(
                    all(form.coeff_monomial(v**d) > 0 for v in x),
                    "Нет положительной чистой степени",
                )
            return
        check(left > 0 and node.keys() == {"ray", "left", "right"})
        ray = node["ray"]
        check(type(ray) is list and len(ray) == 4 and all(type(k) is int for k in ray))
        i, j, a, b = ray
        check(0 <= i < j < n and 1 <= a <= order and 1 <= b <= order and gcd(a, b) == 1)
        for side, changes in (
            ("left", {x[i]: x[i] + a * x[j], x[j]: b * x[j]}),
            ("right", {x[i]: a * x[i], x[j]: x[j] + b * x[i]}),
        ):
            obj = form.as_expr().xreplace(changes)
            visit(node[side], sp.Poly(obj, *x, domain=sp.QQ), left - 1)

    check(status in ("proved", "counterexample", "unresolved"))
    if status == "proved":
        visit(report["tree"], poly, depth)
        check(count == report["work"]["nodes"] and count <= 2 * budget + 1)
    if status == "counterexample":
        pt = report["point"]
        check(
            type(pt) is list
            and len(pt) == n
            and all(type(a) is int and 0 <= a <= (2 * order) ** depth for a in pt)
        )
        check(gcd(*pt) == 1)
        value = Q(poly.eval(dict(zip(x, pt, strict=True))))
        check(str(value) == report["value"] and (value < 0 or (strict and value == 0)))
