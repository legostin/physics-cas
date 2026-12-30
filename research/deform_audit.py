"""Independent theta quadrature, enumeration of mixed moments and low-shell checks."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

from physics_cas.casimir_shells import check, constant
from physics_cas.deform_bounds import leading
from physics_cas.evolve_model import point, root

from .hessian_audit import ctx, grid, val, within


def small(table):
    """Check the two short formulae against the original general shell algorithm."""
    total = 0
    for row in table["finite"]:
        n = row["n"]
        for m, x, y in row["head"]:
            for u, b in ((2, x), (3, y)):
                direct = (constant(n, u, (m,)) - constant(n, u - 1, (m,))).scale(1 / leading(n, m))
                factor = root(Q(1, u), 45) if n % 2 else point(Q(1))
                short = factor.scale(Q(b))
                check(short.lo <= direct.hi and direct.lo <= short.hi)
                total += 1
    return total


def tensors(z):
    """Expand every ordered component directly on the small example sets."""
    x = z["input"]
    values = []
    for k, _ in enumerate(z["squared"], 1):
        norm = Q(0)
        for js in product(range(z["fields"]), repeat=k):

            def get(key, js=js):
                return sum(prod(Q(v[j]) for j in js) for v in x[key])

            norm += (get("left") - get("right")) ** 2
        values.append(str(norm))
    check(values == z["squared"])
    return values


@lru_cache(maxsize=160)
def theta(t):
    """Direct Taylor series of sum_j exp(-t j² exp(2z)), without a power-sum basis."""
    z = [ctx.one] + [ctx.zero] * 16
    for j in range(1, 10):
        a = -t * j * j
        b = [2 * ctx.exp(a)]
        da = [a * 2**k / ctx.factorial(k) for k in range(1, len(z))]
        for k in range(1, len(z)):
            b.append(sum(i * da[i - 1] * b[k - i] for i in range(1, k + 1)) / k)
        z = [x + y for x, y in zip(z, b, strict=True)]
    return z


def mult(x, y):
    return [sum(x[j] * y[k - j] for j in range(k + 1)) for k in range(len(x))]


def integral(v, m, nodes):
    """Normalized energy through order m. The full trace may vary."""
    n = len(v)
    s = val(n + 4) / 2
    p = sum(v)
    vol = [p**i / ctx.factorial(i) for i in range(m + 1)]
    # Analytic zero terms when the inner part of the integral is reflected.
    result = [-x / s for x in vol]
    result[0] += val("1/2")
    coords = [[v0**i for i in range(m + 1)] for v0 in v if v0]
    count = n - len(coords)
    for u, w in grid(nodes):
        t = ctx.pi * ctx.exp(u)
        row = theta(t)[: m + 1]
        a = [row[0] ** count] + [ctx.zero] * m
        for r in coords:
            a = mult(a, [x * y for x, y in zip(row, r, strict=True)])
        a[0] -= 1
        b = mult(vol, a)
        hi = w * ctx.exp(s * u)
        lo = w * ctx.exp(-2 * u)
        for j in range(m + 1):
            result[j] += hi * b[j] + (-1) ** j * lo * a[j]
    return [y / result[0] for y in result[1:]]


def audit(r):
    checks = {}
    nodes = [52, 72]
    for name in ("measure5", "measure6", "volume"):
        p = r[name]["input"]
        a = [val(x) / p["grid"] for x in p["values"]]
        y, z = [integral(a, len(a), k) for k in nodes]
        check(max(abs(s - t) for s, t in zip(y, z, strict=True)) < ctx.mpf("1e-13"))
        for x, b in zip(z, r[name]["ratios"], strict=True):
            check(val(b[0]) - ctx.mpf("1e-28") <= x <= val(b[1]) + ctx.mpf("1e-28"))
        checks[name] = [ctx.nstr(x, 16) if abs(x) > ctx.mpf("1e-18") else "0" for x in z]
    rays = {}
    for name in ("small", "mixed", "demo", "six", "local", "edge"):
        c = r[name]["coefficient"]
        n, m = c["n"], c["m"]
        v = [ctx.expjpi(val(2 * i) / m) for i in range(m)] + [0] * (n - m)
        a = integral(v, m, nodes[-1])
        check(max(abs(x) for x in a[:-1]) < ctx.mpf("1e-60"))
        b = a[-1] / m
        check(abs(b.imag) < ctx.mpf("1e-60") and within(b.real, c["response"]))
        rays[name] = ctx.nstr(b.real, 16)
    for name, case in (("order5", "measure5"), ("order6", "measure6"), ("varying", "volume")):
        z = r[name]
        check("values" not in z["input"] and "expansion" not in z["input"])
        check(Counter(z["sample"][0]["values"]) == Counter(r[case]["input"]["values"]))
    return {
        "short_terms": small(r["table"]),
        "tensors": {k: tensors(r[k]) for k in ("mixed", "demo", "six", "blind", "trace")},
        "dimension_checks": len(r["table"]["finite"]),
        "ratios": checks,
        "primitive": rays,
        "nodes": nodes,
        "precision": ctx.dps,
    }
