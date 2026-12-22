"""Look for a common exponential form factor without fitting its slope on a grid."""

from itertools import combinations_with_replacement
from math import comb

import sympy as sp

from .realization import Sample, realize
from .synthesis import vector


def _minor(samples, p):
    """A nonzero polynomial minor of the finite-difference constraints, if any.

    A common denominator of degree <= p turns every undressed component
    into a polynomial of degree < p. Its p-th finite difference vanishes.
    """
    u = sp.Symbol("u")
    rows = []
    q = samples[0].center.rows
    for i, j in combinations_with_replacement(range(q), 2):
        for start in range(len(samples) - p):
            window = samples[start : start + p + 1]
            rows.append(
                [
                    sum(
                        (-1) ** r * comb(p, r) * u**r * s.center[i, j] * s.z**k
                        for r, s in enumerate(window)
                    )
                    for k in range(p + 1)
                ]
            )
    a = sp.Matrix(rows)
    # Each minor has degree <= p*(p+1). More evaluations certify an
    # identically rank-deficient constraint matrix if all ranks are low.
    for x in range(1, p * (p + 1) + 2):
        pivots = a.subs(u, x).T.rref()[1]
        if len(pivots) == p + 1:
            sub = a.extract(pivots, range(p + 1))
            return sp.Poly(sub.det(method="domain-ge"), u, domain=sp.QQ)
    return None


def search(samples, degree):
    step = samples[1].z - samples[0].z
    if degree != -1 or any(s.z != samples[0].z + i * step for i, s in enumerate(samples)):
        return {"status": "OUTSIDE_DOMAIN"}, []
    record = {
        "status": "CENTERS_ONLY",
        "step": str(step),
        "reference": str(samples[0].z),
        "minors": [],
        "models": [],
    }
    models = []
    options = {}
    for p in range(1, min(3, (len(samples) - 1) // 2) + 1):
        poly = _minor(samples, p)
        if poly is None:
            record["minors"].append({"cap": p, "status": "UNRESOLVED"})
            continue
        roots = [x for x in sorted(poly.ground_roots()) if x > 1]
        record["minors"].append(
            {"cap": p, "polynomial": vector(poly.all_coeffs()), "roots": vector(roots)}
        )
        for u in roots:
            options[u] = p
    for u, p in sorted(options.items()):
        scaled = [
            Sample(s.z, u**i * s.center, sp.zeros(s.center.rows)) for i, s in enumerate(samples)
        ]
        fit, poles, _ = realize(scaled, -1)
        if len(poles) > p or not fit["minimal_kernel_identified"] or not poles:
            continue
        record["models"].append({"ratio": str(1 / u), "core": fit["action"], "tests": []})
        models.append((1 / u, poles))
    return record, models


def extrapolate(samples, x, left, right, proof):
    """Enclose any single dressed pole on each available equally spaced triple."""
    index = {s.z: s for s in samples}
    records = []

    def interval(s):
        y = left.dot(s.center * right)
        e = left.applyfunc(abs).dot(s.error * right.applyfunc(abs))
        return y - e, y + e

    for mid in samples:
        start = index.get(2 * mid.z - x)
        if start is None:
            continue
        a, b = interval(start)
        c, d = interval(mid)
        sign = 1
        if b < 0 and d <= 0:
            a, b, c, d, sign = -b, -a, -d, -c, -1
        if a <= 0 or c < 0:
            continue
        h = x - mid.z
        lo, hi = c**2 / b, d**2 * (1 + h**2 / (start.z * x)) / a
        proof.triple(start.z, h, a, b, c, d, lo, hi)
        records.append(
            {
                "pair": vector([start.z, mid.z]),
                "sign": sign,
                "interval": vector([lo, hi] if sign > 0 else [-hi, -lo]),
            }
        )
    if not records:
        return {"status": "NO_BOUND"}
    lower = max(sp.Rational(r["interval"][0]) for r in records)
    upper = min(sp.Rational(r["interval"][1]) for r in records)
    if upper < lower:
        return {"status": "INCONSISTENT", "constraints": records}
    return {"status": "CONDITIONAL", "interval": vector([lower, upper]), "constraints": records}
