"""Infer canceling contrasts from a dual fit, then certify them over a calibration interval."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import reduce

import sympy as sp

from .coherence_rank import pivots
from .contrast import dot
from .dual_scale import Fit, minimize
from .reciprocity_rows import at, check
from .scale_laws import bernstein

T = sp.Symbol("t")


def coeffs(expr):
    return tuple(Q(x) for x in reversed(sp.Poly(expr, T, domain=sp.QQ).all_coeffs()))


def expr(row):
    return sum(a * T**i for i, a in enumerate(row) if a)


def controls(poly, l, h, d=None):
    p = coeffs(poly)
    if d is not None:
        check(d >= len(p) - 1)
        p = p + (Q(0),) * (d + 1 - len(p))
    return bernstein(p, l, h)


@dataclass(frozen=True)
class Sample:
    cost: Q
    calibration: Q
    weight: Q
    nuisance: tuple
    support: tuple
    interior: bool

    def report(self):
        return {
            "upper": str(self.cost),
            "calibration": str(self.calibration),
            "weight": str(self.weight),
            "nuisance": list(map(str, self.nuisance)),
        }


def nominal(p):
    rows = [[c[0] for c in z.columns] for z in p.probes]
    full = [[*r, *t.contrast[0]] for r, t in zip(rows, p.probes, strict=True)]
    rank = len(pivots(sp.Matrix(rows)))
    return {"nuisance_rank": rank, "visible": len(pivots(sp.Matrix(full))) - rank}


def basis_fit(rows, n):
    """A rounded LP only proposes an active set. Exact prices and a feasible
    primal iterate certify the full problem, even if this proposal is wrong.
    """
    if len(rows) < 32 or n < 3:
        return minimize(rows, n)
    unit = 10**14

    def small(v):
        return round(v * unit)

    sketch = [(tuple(map(small, b)), (), max(1, small(w)), small(y)) for b, _, w, y in rows]
    try:
        active = set(minimize(sketch, n).prices)
    except ValueError:
        return minimize(rows, n)
    for _ in range(8):
        if not active:
            break
        keys = sorted(active)
        fit = minimize([rows[i] for i in keys], n)
        bad = []
        for i, (b, _, w, y) in enumerate(rows):
            residual = y - dot(b, fit.free) - fit.scale * w
            if residual > 0:
                bad.append((residual / w, i))
        if not bad:
            return Fit(fit.scale, fit.free, (), {keys[i]: v for i, v in fit.prices.items()})
        active.update(i for _, i in sorted(bad, reverse=True)[: n + 1])
    return minimize(rows, n)


def supported(p, segment, t):
    """Relax the segment coordinate first. If the minimizer misses [0,1],
    convexity places a constrained minimizer at the nearer end.
    """
    n = len(p.indices)
    inputs = []
    for z in p.probes:
        b = tuple(at(x, t) for x in z.columns)
        u, v = (at(x, t) for x in z.residuals(segment))
        inputs.append((b, z.width, u, v))

    def solve(weight):
        rows = []
        for b, w, u, v in inputs:
            if weight is None:
                a = (*b, u - v)
                y = u
            else:
                a = b
                y = u + weight * (v - u)
            rows.extend([(a, (), w, y), (tuple(-z for z in a), (), w, -y)])
        return basis_fit(rows, n + (weight is None))

    inner = segment[0] != segment[1]
    sol = solve(None if inner else Q(0))
    weight = sol.free[n] if inner else Q(0)
    if not 0 <= weight <= 1:
        weight = Q(int(weight > 1))
        sol = solve(weight)
        inner = False
    C = sol.free[:n]
    check(sol.scale == max(abs(u + weight * (v - u) - dot(b, C)) / w for b, w, u, v in inputs))
    support = tuple(sorted((i // 2, 1 if i % 2 == 0 else -1) for i in sol.prices))
    return Sample(sol.scale, t, weight, C, support, inner)


def kernel(cols, t):
    """Find a polynomial left null vector. Discard accidental rank losses."""
    m = len(cols)
    if not m:
        return None
    a = sp.Matrix(cols)
    chosen = pivots(a.subs(T, t))
    if len(chosen) != m - 1:
        return None
    if m == 1:
        v = (sp.Integer(1),)
    else:
        mat = a[:, chosen]
        v = tuple(
            (-1) ** i * mat[[k for k in range(m) if i != k], :].det(method="domain-ge")
            for i in range(m)
        )
    g = reduce(sp.Poly.gcd, (sp.Poly(x, T, domain=sp.QQ) for x in v))
    if g.is_zero:
        return None
    parts = tuple(sp.Poly(x, T, domain=sp.QQ).exquo(g).as_expr() for x in v)
    z = sum(v.subs(T, t) for v in parts)
    if not z:
        return None
    parts = tuple(sp.expand(v / z) for v in parts)
    if any(sp.expand(x) != 0 for x in a.T * sp.Matrix(parts)):
        return None
    return parts


def circuit(p, segment, fit):
    """Weights annihilate all nuisance entries as a polynomial identity."""
    columns = []
    for i, sign in fit.support:
        z = p.probes[i]
        b = [sign * expr(x) for x in z.columns]
        if fit.interior:
            l, r = z.residuals(segment)
            b.append(sign * (expr(l) - expr(r)))
        columns.append(b)
    ps = kernel(columns, fit.calibration)
    if ps is None:
        return None
    return [
        (p.probes[i].name, sign, coeffs(v)) for (i, sign), v in zip(fit.support, ps, strict=True)
    ]


def assess(p, segment, terms, l, h):
    probes = {z.name: z for z in p.probes}
    y = [0, 0]
    denom = 0
    cancel = [0] * len(p.indices)
    for name, sign, c in terms:
        z = probes[name]
        q = expr(c)
        if min(controls(q, l, h)) < 0:
            return None
        denom += z.width * q
        for j, row in enumerate(z.columns):
            cancel[j] += sign * q * expr(row)
        for j, row in enumerate(z.residuals(segment)):
            y[j] += sign * q * expr(row)
    check(all(sp.expand(v) == 0 for v in cancel))
    d = max(len(coeffs(x)) for x in (*y, denom)) - 1
    divisor = controls(denom, l, h, d)
    if min(divisor) <= 0:
        return None
    return min(v / w for x in y for v, w in zip(controls(x, l, h, d), divisor, strict=True))


def analyze(p, segment):
    memo = {}
    laws = {}

    def instant(t):
        if t not in memo:
            memo[t] = supported(p, segment, t)
        return memo[t]

    def cell(l, h, steps):
        samples = [instant(t) for t in sorted({l, (l + h) / 2, h})]
        best = min(samples, key=lambda f: f.cost)
        lower = Q(0)
        active = []
        if best.cost:
            tried = set()
            for fit in sorted(samples, key=lambda f: f.cost):
                key = fit.support, fit.interior
                if key in tried:
                    continue
                tried.add(key)
                if key not in laws:
                    laws[key] = circuit(p, segment, fit)
                law = laws[key]
                if not law:
                    continue
                value = assess(p, segment, law, l, h)
                if value is not None and value > lower:
                    lower = value
                    active = [[name, s, list(map(str, c))] for name, s, c in law]
                    if lower == best.cost:
                        break
        check(0 <= lower <= best.cost)
        if steps and lower < best.cost and l < h:
            mid = (l + h) / 2
            a = cell(l, mid, steps - 1)
            b = cell(mid, h, steps - 1)
            floor = min(a[0], b[0])
            if floor > lower:
                return floor, a[1] + b[1]
        return lower, [{"span": [str(l), str(h)], "lower": str(lower), "terms": active}]

    edge = Q(int(p.varies))
    low, proof = cell(-edge, edge, p.depth)
    best = min(memo.values(), key=lambda f: (f.cost, abs(f.calibration), f.calibration))
    check(low <= best.cost)
    return {
        "lower": str(low),
        **best.report(),
        "tight": low == best.cost,
        "pieces": proof,
        "required": sorted({k for row in proof for k, _, _ in row["terms"]}),
    }
