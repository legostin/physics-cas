"""Check conditional optima independently by substitution in both forms."""

from fractions import Fraction as Q

import sympy as sp

from . import ceiling_check, tradeoff_margin
from .ceiling import check
from .tradeoff_problem import directions, polynomial, rows, terms


def verify(r, p):
    def sign(result, f, n, d, strict=False):
        ceiling_check.verify(result, n, dict(f), d, strict, p.limits)

    x = sp.symbols(f"x0:{p.n}")
    a, b = [polynomial(f, x) for f in p.pair]
    sign(r["denominator"], p.pair[1], p.n, p.degree, True)
    if r["denominator"]["status"] != "proved":
        check(not r["trace"] and r["winner"] is None)
        return
    free = sum(c * v for c, v in zip(p.weights[:-1], x[:-1], strict=True))
    s, e, t, f = sp.symbols("s e t f")
    found = False
    iterator = directions(p.n - 1, p.order)
    for step in r["trace"]:
        ray = next(iterator, None)
        check(ray is not None and list(ray) == step["weights"] and not found)
        shares = [Q(k, w * sum(ray)) for k, w in zip(ray, p.weights[:-1], strict=True)]
        check(
            all(u >= 0 for u in shares)
            and sum(u * w for u, w in zip(shares, p.weights[:-1], strict=True)) == 1
        )
        mapping = dict(zip(x, [u * s for u in shares] + [e], strict=True))
        u, v = [obj.xreplace(mapping) for obj in (a, b)]
        diff = sp.expand(p.sign * (b * u - a * v).xreplace({s: free, e: x[-1]}))
        common = sp.expand(b - v.xreplace({s: free, e: x[-1]})) == 0
        check(step["degree"] == (p.degree if common else 2 * p.degree))
        if common:
            diff = sp.cancel(diff / b)
        form = terms(diff, x)
        sign(step["result"], form, p.n, step["degree"])
        if step["result"]["status"] != "proved":
            continue
        found = True
        win = r["winner"]
        check(win["weights"] == list(ray) and win["coefficients"] == list(map(str, shares)))
        check(win["difference"] == rows(form) and sp.expand(diff.xreplace(mapping)) == 0)
        check(win["section"] == [rows(terms(g, (s, e))) for g in (u, v)])
        for lhs, row in zip((u, v), win["curve"], strict=True):
            check(len(row) == p.degree + 1)
            rhs = sum(
                Q(c) * (s + p.weights[-1] * e) ** (p.degree - i) * e**i for i, c in enumerate(row)
            )
            check(sp.expand(lhs - rhs) == 0)
        test = win["monotonicity"]
        signpoly = {tuple(m): Q(c) for c, *m in test["form"]}
        det = (s * f - e * t) * polynomial(signpoly, (s, e, t, f))
        check(sp.expand(det - u * v.xreplace({s: t, e: f}) + v * u.xreplace({s: t, e: f})) == 0)
        if test["status"] == "constant":
            check(det == 0)
        if test["status"] == "nonmonotone":
            for key, k in (("rise", 1), ("fall", -1)):
                i, j, m, n = test["examples"][key]
                check(all(type(l) is int and 0 <= l <= 64 for l in (i, j, m, n)) and i * n > j * m)
                check(k * (u / v).subs({s: m, e: n}) > k * (u / v).subs({s: i, e: j}))
        for key, k in (("nonincreasing", 1), ("nondecreasing", -1)):
            if key in test:
                sign(test[key], {m: k * w for m, w in signpoly.items()}, 4, 2 * p.degree - 2)
                check((test["status"] == key) == (test[key]["status"] == "proved"))
    check(found == (r["winner"] is not None))
    if not found:
        check(next(iterator, None) is None)
    if r["input"]["mode"] == "model":
        tradeoff_margin.verify(r["penalty"])
