"""Independent checks of the KK counts, TT matrix element and spectral weights."""

from fractions import Fraction as Q
from itertools import accumulate, product
from math import ceil, floor, isqrt

import sympy as sy
from mpmath import mp

from physics_cas.casimir_shells import check
from physics_cas.poles_exact import exact

from .poles_inputs import inputs

ctx = mp.clone()
ctx.dps = 70


def val(x):
    return ctx.mpf(str(x))


def jacobi(cut):
    """Jacobi's eight-square formula followed by up to three new axes."""
    r = [1] + [0] * cut
    for d in range(1, cut + 1):
        w = 16 * d**3
        for n in range(d, cut + 1, d):
            r[n] += -w if (n - d) % 2 else w
    a = list(accumulate(r))
    out = {}
    for dim in (9, 10, 11):
        b = a.copy()
        for j in range(1, isqrt(cut) + 1):
            k = j * j
            for t in range(k, cut + 1):
                b[t] += 2 * a[t - k]
        out[dim] = a = b
    return out


def tensor():
    """Contract both cross terms of -F_mu,alpha F_nu^alpha + m² V_mu V_nu.

    Opposite helicities at opposite momenta share a transverse polarization.
    The trace contribution drops out against the null spin-two tensor.
    """
    e, k, m = sy.symbols("e k m", real=True)
    g = sy.diag(1, -1, -1, -1)
    u = sy.Matrix([0, 1, sy.I, 0]) / sy.sqrt(2)
    dual = u.conjugate()
    check(u.dot(g * u) == 0 and dual.dot(g * u) == -1)

    def field(p):
        q = sy.Matrix([e, 0, 0, p])
        return sy.I * (q * u.T - u * q.T)

    a, b = field(k), field(-k)
    t = -(a * g * b.T + b * g * a.T) + 2 * m**2 * u * u.T
    q = sy.expand((dual.T * g * t * g * dual)[0])
    check(sy.simplify(q.subs(k**2, e**2 - m**2) - 4 * e**2) == 0)
    return {"cross_terms": str(q), "on_shell": "4*e**2"}


def at(a, lo, hi):
    return a[floor(hi**2)] - a[ceil(lo**2) - 1]


def exact_counts(row, u, table):
    p = row["transverse"]
    z, w = map(Q, u["outer"])
    a, b = map(Q, u["inner"])
    check(u["poles"] == max(0, table[p][ceil(b * b) - 1] - table[p][floor(a * a)]))
    check(u["pole_ceiling"] == at(table[p], z, w))
    for alpha, n, _ in u["layers"]:
        i = floor((Q(alpha) * z) ** 2)
        check(2 * n == table[row["wrapped"]][i] + 1)


def numbers(z):
    # SI energy units, using hbar first instead of the reduced-mass formula.
    e = val("1.602176634e-19")
    hbar = val("6.62607015e-34") / (2 * ctx.pi)
    G = val("6.67430e-11")
    c = 299792458
    m = hbar * c**5 / (8 * ctx.pi * G * e**2)
    f = hbar * c / e * 10**15
    for x, key in ((m, "planck_sq_ev"), (f, "hbar_c_ev_fm")):
        a, b = map(val, z[key])
        check(a <= x <= b)
    return m, f


def integrated(u, scale, f, row, width):
    energy = u["energy_ev"]
    e = val(u["bin"])
    effective = ctx.zero
    count = 0
    for alpha, n, y in u["layers"]:
        speed = ctx.sqrt(1 - 4 * val(alpha) ** 2)
        check(count <= n and val(y) <= speed + val("1e-65"))
        effective += (n - count) * speed
        count = n
    check(effective >= val(u["effective"]) - val("1e-55"))
    F = ctx.atan((1 - e * e) / val(width)) / ctx.pi if width else ctx.one
    check(F >= val(u["area"]))
    diff = energy**2 - (e * energy) ** 2
    expected = effective * u["poles"] * F * (e * energy) ** 4 / (160 * scale * diff)
    check(expected >= val(u["average"]))
    if not width:
        check(u["single_ceiling"] is not None)
        check(u["pole_ceiling"] * energy**4 / (80 * scale * diff) <= val(u["single_ceiling"]))
    else:
        check(u["single_ceiling"] is None)
    shape = u["shape"]
    if shape:
        check(expected > 1 and 1 / expected <= val(shape["power_max"]))
        check(1 / ctx.sqrt(expected) <= val(shape["overlap_max"]))
        t = ctx.sqrt(2 * row["transverse"] * (1 - 1 / ctx.sqrt(expected)))
        check(f * t / energy >= val(shape["spread_min_fm"]))


def profile():
    # Cross-check permutation averaging with complete small shells and
    # anisotropic radii. The profile need not be reflection invariant.
    checked = 0
    for n in (2, 3, 4):
        points = list(product(range(-3, 4), repeat=n))
        for q in range(1, 10):
            ks = [k for k in points if sum(j * j for j in k) == q]
            if not ks:
                continue
            check(
                all(
                    sum(k[i] * k[j] for k in ks) * n == (q * len(ks) if i == j else 0)
                    for i in range(n)
                    for j in range(n)
                )
            )
            for s in (val("0.1"), val("0.3"), val("1.0")):
                # offset of the second atom in physical units, weight 2/3
                x = [s * (i + 1) / n for i in range(n)]
                z = [t * (i + 1) / (n + 1) for i, t in enumerate(x)]
                power = ctx.fsum((5 + 4 * ctx.cos(ctx.fdot(z, k))) / 9 for k in ks) / len(ks)
                W2 = ctx.fdot(x, x) * 2 / 3
                check(power >= max(0, 1 - q * W2 / (2 * n)) ** 2)
                checked += 1
    return checked


def audit(results):
    rows = [r for k in inputs() for r in results[k]["rows"] if r["cut"] is not None]
    limit = max(r["cut"] for r in rows)
    counts = jacobi(limit)
    totals = {}
    for n, a in counts.items():
        check(tuple(a) == exact(n, limit))
        totals[str(n)] = a[-1]
    tests = theta = 0
    controls = {}
    for key in inputs():
        z = results[key]
        m, f = numbers(z)
        starts = []
        for row in z["rows"]:
            width = Q(z["input"]["width"])
            for u in row["tests"] + [v["witness"] for v in row["search"] if "witness" in v]:
                integrated(u, m, f, row, width)
                tests += 1
                if row["cut"] is not None:
                    exact_counts(row, u, counts)
                    theta += 1
            starts.append([v.get("first_ev") for v in row["search"]])
            c = row["continuous"]
            check((c is None) == bool(width))
            if c and row["cut"] is not None:
                q = Q(c["energy_ev"]) / Q(row["kk_ev"][0])
                check(counts[row["transverse"]][floor(q * q)] == 1 + c["poles_max"])
                check(counts[row["wrapped"]][floor((q / 2) ** 2)] == c["pairs_max"])
        controls[key] = starts
    return {
        "study": "096",
        "digits": ctx.dps,
        "counts": totals,
        "checked_coefficients": len(counts) * (limit + 1),
        "last_square": limit,
        "matrix": tensor(),
        "spectral_checks": tests,
        "exact_windows": theta,
        "profile_checks": profile(),
        "first_ev": controls,
    }
