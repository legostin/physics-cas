"""Check each certificate independently of the position search and harmonic recurrence."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

from .rescale import rat
from .rosen import X, check


def expr(row):
    return sum(Q(v) * X**j for j, v in enumerate(row))


def verify_model(r):
    s, m = r["input"], r["model"]
    k, A = s["degree"], rat(s["amplitude"])
    w = expr(m["profile"])
    d = expr(m["derivative"])
    b = expr(m["strain"])
    check(w == A * X**k and sp.diff(w, X) == d)
    check(sp.expand(4 * X * (1 - X) * d**2 - b) == 0)
    M = Q(m["maximum"])
    c = Q(m["argmax"])
    coeff = list(map(Q, m["factor"]))
    check(0 < c < 1 and M > 0 and coeff[0] > 0 and min(coeff) >= 0)
    check(sp.expand(M - b - (X - c) ** 2 * expr(coeff)) == 0)
    t = expr(m["primitive"])
    mu = Q(m["mean"])
    check(sp.expand(mu + (1 - 2 * X) * t + 2 * X * (1 - X) * sp.diff(t, X) - b) == 0)
    check(mu == k * A * A * Q(comb(4 * k - 2, 2 * k - 1), 4 ** (2 * k - 1)) > 0)
    N = m["count"]
    check(type(N) is int and N >= 0 and N * N * M <= 1 < (N + 1) ** 2 * M)
    check(m["at_zero"] == (N * N * M == 1))
    check(Q(m["first_impossible"]) == 1 - (N + 1) ** 2 * M < 0)
    for n, row, signal in zip(r["orders"], r["curves"], r.get("signals", []), strict=True):
        check(0 < n <= N)
        check(signal == {"n": n, "mean": str(1 - mu * n * n), "minimum": str(1 - M * n * n)})
        # Real part of (cos(2s)+i sin(2s))^n yields cos(2ns).
        cos2 = sum(
            (-1) ** j * comb(n, 2 * j) * (1 - 2 * X) ** (n - 2 * j) * (4 * X * (1 - X)) ** j
            for j in range(n // 2 + 1)
        )
        y = sp.expand((1 - cos2) / 2)
        check(sp.expand(1 - n * n * b.subs(X, y) - expr(row)) == 0)


def verify(r):
    if r["input"]["mode"] == "slab":
        verify_model(r)
    else:
        check(not r["model"] and not r["orders"])
        check([expr(x) for x in r["input"]["curves"]] == [expr(x) for x in r["curves"]])
    s = r["sensor"]
    source = r["input"]
    if source["mode"] == "slab":
        check(r["orders"] == source.get("orders", []))
        count = r["model"]["count"]
        check(r["status"] == ("aliased" if count >= 2 else "unique" if count else "empty"))
    else:
        check(source["mode"] == "sensor" and r["status"] == s["status"])
    if not s:
        check(not r["curves"])
        return
    a, b = map(Q, s["range"])
    check((a, b) == tuple(map(rat, source.get("range", [0, 1]))) and 0 <= a < b <= 1)
    check(0 <= Q(s["error"]) == rat(source.get("error", 0)))
    x = Q(s["x"])
    lo, hi = Q(s["lower"]), Q(s["upper"])
    check(s["precision_met"] == (hi - lo <= rat(source.get("precision", "1/10000"))))
    check(0 <= s["steps"] <= source.get("budget", 64))
    rows = [sp.Poly(expr(row), X, domain=sp.QQ) for row in r["curves"]]
    vals = [Q(f.eval(x)) for f in rows]
    check(a <= x <= b and 0 <= lo <= hi and list(map(str, vals)) == s["values"])
    check(lo == min(abs(c - d) for c, d in combinations(vals, 2)))
    cover(rows, a, b, s["cover"], hi)
    if c := s.get("crossing"):
        u, v = map(Q, c["bracket"])
        cap = Q(c["cap"])
        check(a < u <= x <= v < b and u < v and cap < lo)
        cover(rows, a, u, c["exterior"][0], cap)
        cover(rows, v, b, c["exterior"][1], cap)
        i, j, k = c["order"]
        check(sorted((i, j, k)) == [0, 1, 2])
        pairs = [tuple(c["rising"]), tuple(c["falling"])]
        check(set(pairs) == {(i, j), (j, k)})
        f, g = [rows[i] - rows[j] for i, j in pairs]
        check(0 < f.eval(u) < g.eval(u) and 0 < g.eval(v) < f.eval(v))
        check(sp.expand((f - g).as_expr() - expr(c["crossing"])) == 0)
        for h, coeff, sgn in zip((f, g), c["derivatives"], (1, -1), strict=True):
            values = tuple(map(Q, coeff))
            check(min(sgn * y for y in values) > 0)
            band(h.diff(), values, u, v)
    error = Q(s["error"])
    check(
        s["status"]
        == ("separated" if 2 * error < lo else "overlap" if hi <= 2 * error else "unresolved")
    )


def cover(rows, a, b, pieces, hi):
    last = a
    for piece in pieces:
        i, j = piece["pair"]
        l, u = map(Q, piece["slab"])
        check(l == last and l < u <= b and 0 <= i < j < len(rows))
        last = u
        v = tuple(map(Q, piece["controls"]))
        check(max(map(abs, v)) == Q(piece["bound"]) <= hi)
        band(rows[i] - rows[j], v, l, u)
    check(last == b)


def band(f, v, l, u):
    # Independent check at k+1 rational nodes, also valid for constant differences.
    k = len(v) - 1
    check(f.degree() <= k)
    for a0 in range(k + 1):
        t = Q(a0, k or 1)
        check(
            Q(f.eval(l + (u - l) * t))
            == sum(p * comb(k, z) * t**z * (1 - t) ** (k - z) for z, p in enumerate(v))
        )
