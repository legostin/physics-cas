"""Independent Fourier expansion with binomial coefficients and explicit node phases."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm

import sympy as sp

from physics_cas.shield_modes import check


def expand(modes, powers):
    """Full Laurent series of ∏(1−cos(w·x))^k, including constants."""
    total = sum(powers)
    table = Counter()
    for js in product(*(range(-u, u + 1) for u in powers)):
        p = tuple(
            sum(i * j for i, j in zip(js, col, strict=True)) for col in zip(*modes, strict=True)
        )
        w = (-1) ** (sum(js) % 2)
        for d, j in zip(powers, js, strict=True):
            w *= comb(2 * d, d + j)
        table[p] += w
    return {k: Q(w, 2**total) for k, w in table.items() if w and any(k)}


def effect(nodes, p):
    """Direct average at the listed phases. No subgroup or divisibility test."""
    hist = Counter()
    total = 0
    for x, y, c in nodes:
        if c:
            hist[(p[0] * x + p[1] * y) % 1] += c
            total += c
    if len(hist) == 1:
        check(hist[0] == total)
        return Q(1)
    if len(set(hist.values())) == 1 and all((k * len(hist)) % 1 == 0 for k in hist):
        return Q(0)
    z = sp.Symbol("z")
    m = lcm(*(k.denominator for k in hist))
    t = sp.Poly(sum(c * z ** int(k * m) for k, c in hist.items()), z, domain="QQ")
    p = sp.Poly(sp.cyclotomic_poly(m, z), z, domain="QQ")
    t = t.rem(p)
    if t.is_zero:
        return Q(0)
    return [str(Q(t.nth(i)) / total) for i in range(p.degree())]


def mean(value):
    if not isinstance(value, list):
        return [value]
    return list(map(Q, value))


def test(r):
    m = r["response"]
    modes = m["harmonics"]
    frame = sp.Matrix(m["frame"])
    w = sp.Matrix(modes) * frame
    check(frame.det() != 0 and w.tolist() == m["modes"])
    for key, values in m["coefficients"].items():
        a, b, c = map(Q, m["targets"][key])
        check(w.T * sp.diag(*map(sp.Rational, values)) * w == sp.Matrix([[a, b], [b, c]]))
    z = r["test"]
    degree = z["degree"]
    columns = list(map(tuple, z["columns"]))
    check(len(set(columns)) == len(columns) == z["minimum_at_least"])
    absent = "nodes" not in z
    common = "common" in r["input"].get("changes", {})
    changed = "changes" in r["input"]
    horizon = degree if absent or common else degree + 1
    nodes = [tuple(map(Q, node)) for node in z.get("nodes", [])]
    if nodes:
        check(nodes[0][0:2] == (0, 0) and nodes[0][2] > 0)
        check(len({(x, y) for x, y, c in nodes if c}) == z["copies"])
    records = {}
    support = set()
    locations = {}
    count = 0
    for powers in product(range(horizon + 1), repeat=len(modes)):
        d = sum(powers)
        if not 1 <= d <= horizon:
            continue
        poly = expand(modes, powers)
        count += 1
        if d <= degree:
            support.update(poly)
        if absent or common:
            continue
        visible = {}
        for p, coef in poly.items():
            if p not in locations:
                locations[p] = effect(nodes, p)
            if locations[p]:
                visible[p] = [coef * x for x in mean(locations[p])]
        if visible:
            records[powers] = visible
    check(len(support) == z["required"])
    for x, y in columns:
        for u, v in columns:
            check((x, y) == (u, v) or (x - u, y - v) in support)
    info = {
        "monomials": count,
        "differences": len(columns) * (len(columns) - 1),
        "checked_phases": len(locations),
    }
    if absent:
        check(z["status"] == "insufficient" and len(columns) > z["budget"])
        return info
    if common:
        key = z["first"]["channel"]
        check(any(map(Q, m["targets"][key])) and z["status"] == "exposed")
        return info
    first = min(map(sum, records), default=horizon + 1)
    check(first == z["through"] + 1 and (first > degree) == (z["status"] == "cancelled"))
    if not records:
        check("first" not in z)
        return info
    active = {k: v for k, v in records.items() if sum(k) == first}
    check(set().union(*(set(x) for x in active.values())) == set(map(tuple, z["leading"])))
    mark = z["first"]
    actual = active[tuple(mark["powers"])][tuple(mark["harmonic"])]
    expected = list(map(Q, mark["mean_coefficient"]))
    check(
        actual == expected
        or (len(actual) == 1 and expected[0] == actual[0] and not any(expected[1:]))
    )
    if changed:
        return info
    rows = {tuple(v["powers"]): v for v in z["curvatures"]}
    check(rows.keys() == active.keys())
    forms = []
    for powers, terms in active.items():
        a = sp.zeros(2)
        for p, value in terms.items():
            check(len(value) == 1)
            vec = frame.T * sp.Matrix(p)
            a -= value[0] * vec * vec.T
        x, y, h = map(Q, rows[powers]["mean_hessian"])
        check(
            sp.Matrix([[x, y], [y, h]]) == a
            and set(terms) == set(map(tuple, rows[powers]["harmonics"]))
        )
        forms.append(a)
    rank = sp.Matrix([[a[0, 0] - a[1, 1], a[0, 1]] for a in forms]).rank()
    singular = sp.Matrix.vstack(*forms).rank() < 2
    check(
        ("singular" if singular else ("isotropic", "fixed", "unfixed")[rank]) == r["mass"]["kind"]
    )
    if rank == 1 and not singular:
        cross = Q(r["mass"]["mixed_squared"])
        check(all((a * b - b * a).is_zero_matrix for a, b in product(forms, repeat=2)))
        for a in forms:
            dx = a[0, 0] - a[1, 1]
            check(dx**2 == cross * (dx**2 + 4 * a[0, 1] ** 2))
    return info | {"mass_rank": int(rank), "terms": len(forms)}
