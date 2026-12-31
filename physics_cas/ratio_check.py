"""Verify both ends from the original polynomials, without the split heuristic."""

from fractions import Fraction as Q
from math import gcd

import sympy as sp

from .ceiling import check
from .ratio_cones import max_ray


def verify(r, p):
    x = sp.symbols(f"x0:{p.size}")
    obj = sum(a * v for a, v in zip(p.prices, x[:-1], strict=True))
    forms = [sp.Poly.from_dict(f, *x, domain=sp.QQ).as_expr() for f in p.forms]
    bound = max_ray(p.degree, p.order)
    lo, hi = r["lower"], r["upper"]

    def visit(tree, fs, depth):
        check(type(tree) is dict)
        if "weight" in tree:
            check(tree.keys() == {"weight"})
            w = Q(tree["weight"])
            check(0 <= w <= 1)
            expr = (1 - w) * fs[0] + w * fs[1]
            test = sp.Poly(expr, *x, domain=sp.QQ)
            check(all(c >= 0 for c in test.coeffs()), "В листе остался отрицательный коэффициент")
            return 1
        check(depth > 0 and tree.keys() == {"ray", "left", "right"})
        ray = tree["ray"]
        check(type(ray) is list and len(ray) == 4 and all(type(k) is int for k in ray))
        i, j, a, b = ray
        check(0 <= i < j < p.size and 1 <= a <= bound and 1 <= b <= bound and gcd(a, b) == 1)
        count = 1
        for side, sub in (
            ("left", {x[i]: x[i] + a * x[j], x[j]: b * x[j]}),
            ("right", {x[i]: a * x[i], x[j]: x[j] + b * x[i]}),
        ):
            count += visit(tree[side], [f.xreplace(sub) for f in fs], depth - 1)
        return count

    if lo is not None:
        n = Q(lo["factor"])
        check(n > p.floor)
        e = (obj + x[-1]) / (n - p.floor)
        count = visit(lo["tree"], [f.subs(x[-1], e) for f in forms], p.depth)
        check(count == lo["work"]["nodes"])
        if r["status"] == "sharp":
            path = lo["path"]
            u = path["vertex"]
            check(
                len(u) == p.size - 1
                and all(type(k) is int and 0 <= k <= (2 * bound) ** p.depth for k in u)
            )
            t = sp.Symbol("t")
            E = Q(path["energy"])
            check(E > 0)
            d = dict(zip(x, [v * (1 + t) for v in u] + [E], strict=True))
            check((obj.subs(d) - (n - p.floor) * E * (1 + t)).expand() == 0)
            for f, row in zip(forms, path["curves"], strict=True):
                q = sp.Poly(f.subs(d), t, domain=sp.QQ)
                check([str(q.nth(i)) for i in range(p.degree + 1)] == row)
                check(q.LC() < 0 and all(y <= 0 for y in q.all_coeffs()))
    if hi is not None:
        pt = hi["point"]
        check(
            type(pt) is list
            and len(pt) == p.size
            and all(type(a) is int and 0 <= a <= (2 * bound) ** p.depth for a in pt)
        )
        check(gcd(*pt) == 1)
        e = Q(hi["at"][-1])
        check(e > 0 and pt[:-1] == hi["at"][:-1])
        d = dict(zip(x, pt[:-1] + [e], strict=True))
        actual = Q(p.floor + obj.subs(d) / e)
        check(actual == Q(hi["ratio"]) and e * (Q(hi["factor"]) - actual) == pt[-1])
        for f, v in zip(forms, hi["values"], strict=True):
            check(Q(f.subs(d)) == Q(v) < 0)
        if lo:
            check(Q(lo["factor"]) < actual)
    if r["status"] == "bracket":
        check(lo and hi and Q(hi["factor"]) - Q(lo["factor"]) == p.step)
