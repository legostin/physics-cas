"""Column lattices, exhaustive small products and high-precision profile checks."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

import sympy as sp
from mpmath import mp
from sympy.matrices.normalforms import hermite_normal_form

from physics_cas.shield_fourier import schemes
from physics_cas.torus_masks import check, integer, solve
from physics_cas.torus_metric import find
from physics_cas.vacuum import first


def basis(n):
    z = sp.Symbol("z")
    f = sp.Poly(sp.cyclotomic_poly(n, z), z)
    out = []
    for i in range(n):
        r = sp.Poly(z**i, z).rem(f)
        out.append([int(r.nth(k)) for k in range(f.degree())])
    return out


def lattice(g, table):
    # A completely separate arbitrary-exponent test. Appending the target
    # must not enlarge the integral column lattice.
    n = g.order
    columns = [table[int(n * x)] + table[int(n * y)] for x, y in g.nodes()]
    u = table[0] + [-t for t in table[0]]
    h = hermite_normal_form(sp.Matrix(columns).T)
    return columns, u, h == hermite_normal_form(h.row_join(sp.Matrix(u)))


def exhaustive(columns, u, include):
    n = len(columns)
    masks = {str(k): {"count": 0, "subset": []} for k in (-1, 1)}
    seen = 0
    for size in range(1, n + 1):
        for a in combinations(range(n), size):
            if include and a[0]:
                continue
            seen += 1
            total = list(map(sum, zip(*(columns[i] for i in a), strict=True)))
            for k in (-1, 1):
                if total == [k * t for t in u]:
                    m = masks[str(k)]
                    m["count"] += 1
                    if not m["subset"]:
                        m["subset"] = list(a)
    return masks, seen + int(not include)


def sweep():
    counts = Counter()
    outcomes = Counter()
    both, one = [], []
    total, fit, small, checked = 1, 0, 0, 0
    for n in range(2, 41):
        table = basis(n)
        for g in schemes(n):
            cols, u, ok = lattice(g, table)
            data = integer(g)
            counts[data["kind"]] += 1
            check(ok == ("positive" in data))
            if ok:
                check(list(sp.Matrix(cols).T * sp.Matrix(data["positive"])) == u)
            if n <= 10:
                for include in (True, False):
                    m, t = exhaustive(cols, u, include)
                    results = solve(g, include)
                    check(m == results["masks"] and t == results["searched"])
                    checked += t
                small += 1
            if n > 24:
                continue
            total += 1
            if first(g) < 4:
                continue
            masks = solve(g, True)["masks"]
            signs = [k for k, m in sorted(masks.items()) if m["count"]]
            if not signs:
                check(not ok)
                outcomes[data["kind"]] += 1
            elif len(signs) == 1:
                one.append({"scheme": g.record(), "sign": int(signs[0])})
                outcomes["one"] += 1
            else:
                outcomes["both"] += 1
            if find(g, 5, 2)[0]:
                fit += 1
                if len(signs) == 2:
                    both.append(g.record())
    return {
        "through_40": {"kinds": dict(counts), "lattice_tests": sum(counts.values())},
        "through_10": {"groups": small, "subsets_both_policies": checked},
        "through_24": {
            "all": total,
            "degree_at_least_four": sum(outcomes.values()),
            "outcomes": dict(outcomes),
            "five_extra": fit,
            "five_extra_both": both,
            "one_sign": one,
        },
    }


def profile(d):
    # Evaluate the compact directions and their derivatives directly.
    # The search only manipulates rational data. Here we differentiate
    # the trigonometric map itself, for every copy and three angle pairs.
    ctx = mp.clone()
    ctx.dps = 100
    pi, sin, cos, sqrt, diff = ctx.pi, ctx.sin, ctx.cos, ctx.sqrt, ctx.diff
    x = ctx.mpf(d["input"]["scale_sq"])
    pts = [tuple(map(Q, t)) for t in d["phases"]]
    c = [(2 * pi * ctx.mpf(str(a)), 2 * pi * ctx.mpf(str(b))) for a, b in pts]
    n = len(pts)
    m = d["kinetic"].get("extra")
    p = m["size"] if m else 0
    if m:
        r, t = m["wind"]
        h = m["slope"]
        A, B = [sqrt(ctx.mpf(z)) for z in m["squares"]]

    def f(i, u, v):
        if i < n:
            a, b = c[i]
            return x * ((cos(u + a) + cos(v + b)) / 2 - 1)
        j = i - n
        return A * cos(r * u + 2 * pi * j / p) + B * cos(t * v + 2 * pi * h * j / p)

    errors = []
    angles = [(0, 0), (pi / 7, -pi / 12), (sqrt(2), sqrt(3))]
    for u, v in angles:
        y = [f(i, u, v) for i in range(n + p)]
        a = [diff(lambda w, i=i, v=v: f(i, w, v), u) for i in range(n + p)]
        b = [diff(lambda w, i=i, u=u: f(i, u, w), v) for i in range(n + p)]
        errors.extend(
            [sum(y) + n * x, sum(a), sum(b), ctx.fdot(a, a) - x, ctx.fdot(b, b) - x, ctx.fdot(a, b)]
        )
        for k, (s, w) in enumerate(c):
            errors.append(-y[k] - x * (sin((u + s) / 2) ** 2 + sin((v + w) / 2) ** 2))
            for key, sign in d["signs"].items():
                value = sum(f(i, u + s, v + w) + x for i in d["sectors"][key])
                errors.append(
                    value - sign * x * sin((u + s + v + w) / 2) * sin((v + w - u - s) / 2)
                )
                # The same computation using only products at the original angles.
                z, z2 = pts[k]
                indices = [
                    pts.index(((pts[i][0] + z) % 1, (pts[i][1] + z2) % 1))
                    for i in d["sectors"][key]
                ]
                check(not d["input"]["include"] or k in indices)
                errors.append(value - sum(y[i] + x for i in indices))
            if m:
                shift = m["shifts"][k]
                errors.extend(f(n + i, u + s, v + w) - y[n + (i + shift) % p] for i in range(p))
        if p == 5:
            e = 1 if h == 2 else -1
            cubic = (
                3 * A * B * (A * cos(2 * r * u - e * t * v) + B * cos(r * u + e * 2 * t * v)) / 4
            )
            errors.append(sum(z**3 for z in y[n:]) / p - cubic)
            if u == v == 0:
                check(cubic > 0)
        elif p and m["power"]["order"] > 3:
            errors.append(sum(z**3 for z in y[n:]))
    check(max(map(abs, errors)) < ctx.mpf("1e-80"), "Профиль не совпадает с целевыми значениями")
    return len(errors)


def audit(results):
    data = sweep()
    data["profiles"] = {k: profile(d) for k, d in results.items() if d["status"] == "embedded"}
    data["numeric"] = {"angles": 3, "digits": 100, "absolute_tolerance": "1e-80"}
    return data
