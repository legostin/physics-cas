"""Independent Mellin integrals, individual derivatives and straight-ray checks."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod

from physics_cas import facet
from physics_cas.casimir_shells import check

from .escape_audit import cube
from .facet_inputs import family, inputs
from .hessian_audit import ctx, grid, val, within


@lru_cache(maxsize=8192)
def theta(z):
    # Return theta and its negative logarithmic derivative with respect to log(z).
    q = ctx.exp(-z)
    mag = ctx.one
    derivative = ctx.zero
    for j in range(1, 41):
        part = 2 * q ** (j * j)
        mag += part
        derivative += z * j * j * part
        if part < ctx.mpf("1e-108"):
            break
    return mag, derivative / mag


@lru_cache(maxsize=256)
def integral(squares, p, order=116):
    """Split at t=pi and reflect the short-time part in each dimension."""
    u = val(p) / 2
    h = u - val(len(squares)) / 2
    V = 1 / ctx.sqrt(prod(squares))
    groups = Counter(squares)
    result = V / h - 1 / u
    shares = {a: V / (2 * h) for a in groups}
    intervals = (0, val("9/2")) if max(squares) > 2 else (0,)
    for x, w in ((left + t, weight) for left in intervals for t, weight in grid(order)):
        time = ctx.pi * ctx.exp(x)
        for reflected, coeff in [(False, w * ctx.exp(u * x)), (True, w * V * ctx.exp(-h * x))]:
            data = {a: theta(time / a if reflected else time * a) for a in groups}
            product = prod(data[a][0] ** freq for a, freq in groups.items())
            result += coeff * (product - 1)
            for a, (_, moment) in data.items():
                q = product * moment
                shares[a] += coeff * ((product - 1) / 2 - q if reflected else q)
    c = ctx.pi**u / ctx.gamma(u)
    F = c * result
    W = [c * shares[a] / u for a in squares]
    check(abs(F - sum(W)) < ctx.mpf("1e-37") * F)
    return F, [m * a**u for a, m in zip(squares, W, strict=True)]


def packed(x):
    return ctx.nstr(x, 24)


def evaluate(row):
    s = row["face"]
    g = [t["square"] for t in s["axes"]]
    sq = tuple(val(a) / min(g) for a in g)
    p = row["power"]
    a = [val(row["prices"][i]) for i in row["order"][:-1]]
    F, w = integral(sq, p)
    price = sum(y * x ** (-val(p) / 2) for x, y in zip(sq, a, strict=True))
    check(within(F, s["value"]))
    if p % 2 == 0 or min(g) == max(g):
        exact = sum(
            Q(row["prices"][i]) * Q(min(g), m) ** (p // 2)
            for i, m in zip(row["order"][:-1], g, strict=True)
        )
        check(Q(s["price"][0]) <= exact <= Q(s["price"][1]))
    else:
        check(within(price, s["price"]))
    check(within(F / price, s["ratio"]))
    check(all(within(m, r["plane"]) for r, m in zip(s["axes"], w, strict=True)))
    check(max(m / y for y, m in zip(a, w, strict=True)) <= val(s["weighted"]))
    straight = []
    for line in row["rays"]:
        k = line["size"]
        c = cube(k, p, 116)
        check(within(c, line["cube"]))
        straight.append(c / sum(a[:k]))
    check(within(max(straight), row["straight"]))
    if "path" in row:
        path = row["path"]
        check(sum(map(Q, path["velocity"])) == 0 and prod(map(Q, path["squares"])) == 1)
        active = [i for i, x in enumerate(path["velocity"]) if Q(x) == -1]
        check(sorted(path["first"]) == active)
        x = tuple(val(path["squares"][i]) for i in active)
        f = integral(x, p)[0]
        c = sum(val(row["prices"][i]) * v ** (-val(p) / 2) for i, v in zip(active, x, strict=True))
        signed = val(row["scale"]) * c - f
        check(signed < 0 and within(signed, path["leading"]))
    return {
        "n": len(g) + 1,
        "energy": packed(F),
        "ratio": packed(F / price),
        "gradients": list(map(packed, w)),
    }


def generated():
    data = []
    for n in range(3, 25):
        r = facet.study(family(n))
        check(r["hidden"] and r["path"]["form"] == "offset")
        q = Q(r["separator"])
        check(Q(r["straight"][1]) < q < Q(r["critical"][0]))
        check(Q(r["path"]["leading"][1]) < 0)
        probe = evaluate(r)
        z = r["face"]["axes"]
        data.append(
            {
                "n": n,
                "straight": r["straight"],
                "scale": r["separator"],
                "critical": r["critical"],
                "squared_ratio": str(Q(z[-1]["square"], z[0]["square"])),
                "observed": probe["ratio"],
            }
        )
    return data


def validate_order(row):
    n = row["n"]
    a = tuple(map(Q, row["prices"]))
    for k in range(1, n):
        cheapest = min(sum(t) for t in combinations(a, k))
        check(cheapest == Q(row["rays"][k - 1]["cost"]))


def extremum(row):
    def objective(q):
        w = integral((ctx.one, q, q), 8)[1]
        return w[0] / val("2.02") - w[1] / val("2.5")

    q = ctx.findroot(objective, (val("1.55"), val("1.6")), tol=ctx.mpf("1e-38"))
    F, w = integral((ctx.one, q, q), 8)
    scale = F / (val("2.02") + 5 / q**4)
    check(abs(w[0] / val("2.02") - scale) < ctx.mpf("1e-33"))
    check(abs(F - integral((ctx.one, q, q), 8, 88)[0]) < ctx.mpf("1e-30"))
    check(within(scale, row["critical"]))
    root_checks = []
    for key in ("lower", "upper"):
        pts = row["crossings"][key]
        y = []
        for t in pts:
            x = val(t["q"])
            z = val("2.02") + 5 / x**4 - integral((ctx.one, x, x), 8)[0]
            check(within(z, t["energy"]))
            y.append(z)
        check(y[0] * y[1] < 0)
        root_checks.append(list(map(packed, y)))
    return {"q": packed(q), "scale": packed(scale), "endpoints": root_checks}


def audit(rows):
    values = {}
    for key in inputs():
        row = rows[key]
        if row["n"] <= 8:
            validate_order(row)
        values[key] = evaluate(row)
    return {
        "values": values,
        "example": extremum(rows["window"]),
        "series": generated(),
        "digits": ctx.dps,
        "quadrature": [88, 116],
    }
