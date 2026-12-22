"""Test differential relations between two normalized form factors."""

from itertools import permutations, product

import sympy as sp

from .bands import Band, Region, dot, scale
from .layered import _number, _rows
from .synthesis import vector

Q = sp.Rational


def _input(rows, spec):
    if not isinstance(spec, dict) or not {"components", "holdout"} <= set(spec) <= {
        "components",
        "holdout",
        "slope",
    }:
        raise ValueError("Нужны две компоненты опорной кривой и отложенные точки")
    if any(
        len(r.probe.left) != 1 or r.probe.left[0] * r.probe.right[0] != 1 or r.bias for r in rows
    ):
        raise ValueError("Для link нужны единичные скалярные пробы без калибровок")
    parts = _rows(spec["components"], 4, 2, 2)
    for a, da, m, dm in parts:
        if not (a > da >= 0 and m > dm >= 0):
            raise ValueError("Нужны положительные интервалы для нормировок и масс")
    raw = spec["holdout"]
    if not isinstance(raw, list) or len(raw) > len(rows):
        raise ValueError("Нужен список отложенных точек")
    reserved = {_number(z) for z in raw}
    if not reserved <= {Q(r.probe.z) for r in rows} or any(
        r.probe.z == 0 and not r.lo <= 1 <= r.hi for r in rows
    ):
        raise ValueError("Проверьте отложенные точки и нормировку при нуле")
    train = [r for r in rows if r.probe.z > 0 and Q(r.probe.z) not in reserved]
    if not train:
        raise ValueError("Нет данных для обучения")
    return parts, train, [r for r in rows if Q(r.probe.z) in reserved]


def _box(parts):
    (a, da, m, dm), (b, db, n, dn) = parts
    return [
        ((a - da) / (a - da + b + db), (a + da) / (a + da + b - db)),
        ((m - dm) ** 2, (m + dm) ** 2),
        ((n - dn) ** 2, (n + dn) ** 2),
    ]


def _cleared(w, p, q, z, y):
    # k must exceed C/E at the upper edge and be below C/E at the lower.
    f = (
        w * p * (p + z) * (q + z) ** 2
        + (1 - w) * q * (q + z) * (p + z) ** 2
        - y * (p + z) ** 2 * (q + z) ** 2
    )
    e = z * (w * p * (q + z) ** 2 + (1 - w) * q * (p + z) ** 2)
    return f, e


def _first(parts, train, proof):
    box = _box(parts)
    abc = sp.symbols("a b c")
    params = [
        sp.Poly(l + (h - l) * x, *abc, domain=sp.QQ) for (l, h), x in zip(box, abc, strict=True)
    ]
    edges = [[_cleared(*params, Q(r.probe.z), Q(y)) for y in (r.hi, r.lo)] for r in train]
    for i, j in permutations(range(len(train)), 2):
        x, u = edges[i][0]
        y, v = edges[j][1]
        p = x * v - y * u
        margin = p.TC() + sum(min(0, a) for a in p.coeffs()) if p.TC() > 0 else 0
        if margin > 0:
            pair = [(Q(train[i].probe.z), Q(train[i].hi)), (Q(train[j].probe.z), Q(train[j].lo))]
            proof.incompatible(box, pair, p, margin)
            return {
                "status": "EXCLUDED",
                "box": [vector(v) for v in box],
                "constraints": [vector(r) for r in pair],
                "margin": str(margin),
                "polynomial": [[*idx, str(c)] for idx, c in p.terms()],
            }
    return {"status": "UNRESOLVED"}


def _terms(parts, r):
    # A + k z A' + l z² A''/2 in the spacelike variable z.
    z = Q(r.probe.z)
    norm = sum(a for a, _, _, _ in parts)
    return tuple(
        sum(a * m**2 / (m**2 + z) * (-z / (m**2 + z)) ** i for a, _, m, _ in parts) / norm
        for i in range(3)
    )


def _small(region):
    # Interior of this triangle is sufficient for a decreasing image of
    # every positive monopole. Order by common denominator, then L1 norm.
    for d in range(1, 13):
        points = [(Q(i, d), Q(j, d)) for i in range(-d, 2 * d + 1) for j in range(i - d, d + 1)]
        for pt in sorted(points, key=lambda v: (sum(map(abs, v)), v)):
            if all(dot(h.row, pt) <= h.rhs for h in region.rows):
                return pt
    return region.point


def compare(rows, spec, proof):
    parts, train, test = _input(rows, spec)
    out = {"constant": _first(parts, train, proof)}
    bands = []
    for r in train:
        a, b, c = _terms(parts, r)
        bands.append(Band((b, c), Q(r.lo) - a, Q(r.hi) - a))
    region = Region(2, bands, cuts=[((-1, 0), 1), ((0, 1), 1), ((1, -1), 1)])
    faces = [(h.row, h.rhs) for h in region.rows]
    if region.point is None:
        proof.bound(faces, (0, 0), -1, region.contradiction)
        out["second"] = {"status": "EXCLUDED_CENTRAL_TRIANGLE"}
        return out
    coeff = _small(region)
    region.check_point(coeff)
    proof.point(faces, coeff)

    def interval(direction, offset=0):
        result = region.project(direction)
        proof.bound(faces, direction, result.hi.value, result.hi.weights)
        proof.bound(faces, scale(direction, -1), -result.lo.value, result.lo.weights)
        return vector([offset + result.lo.value, offset + result.hi.value])

    second = {
        "status": "CENTRAL_WITNESS",
        "coefficient": vector(coeff),
        "ranges": [interval((1, 0)), interval((0, 1))],
        "holdout": [],
    }
    for r in test:
        a, b, c = _terms(parts, r)
        val = a + dot(coeff, (b, c))
        span = interval((b, c), a)
        proof.check_value(a, b, c, coeff, val)
        second["holdout"].append(
            {
                "z": str(r.probe.z),
                "prediction": str(val),
                "matches": bool(r.lo <= val <= r.hi),
                "range": span,
            }
        )
    out["second"] = second
    if "slope" in spec:
        out["slope"] = _slope(parts, train + test, coeff, spec["slope"], proof)
    return out


def _normal(parts):
    total = sum(a for a, _, _, _ in parts)
    return sum(a / m**2 for a, _, m, _ in parts) / total


def _chord(parts, rows, coeff, scale_factor, proof):
    """Envelope for every normalized positive spectrum in the mass window."""
    lo = 1 / max(m + dm for _, _, m, dm in parts) ** 2
    hi = 1 / min(m - dm for _, _, m, dm in parts) ** 2
    k, l = coeff
    if lo == hi:
        return None
    best = None
    u = sp.Symbol("u")
    for r in rows:
        z = Q(r.probe.z)
        if not z:
            continue
        a = 1 + z * u
        num = a**2 - k * z * u * a + l * (z * u) ** 2
        value = num / a**3
        left, right = value.subs(u, lo), value.subs(u, hi)
        beta = (left - right) / (hi - lo)
        if beta <= 0:
            continue
        alpha = left + beta * lo
        slack = sp.Poly((alpha - beta * u) * a**3 - num, u)
        remaining = slack.exquo(sp.Poly((u - lo) * (hi - u), u))
        c, b, d = [remaining.nth(j) for j in range(3)]
        if min(remaining.eval(lo), remaining.eval(hi), 2 * d * lo * hi + b * (lo + hi) + 2 * c) < 0:
            continue
        bound = (alpha - Q(r.lo)) * scale_factor * (1 + k) / beta
        if best is None or bound < best[0]:
            best = bound, z, Q(r.lo), alpha, beta, d, b, c
    if best is None:
        return None
    bound, z, lower, alpha, beta, d, b, c = best
    proof.chord(lo, hi, z, k, l, alpha, beta, d, b, c, lower, scale_factor, bound)
    return {
        "inverse_mass_squared": vector([lo, hi]),
        "z": str(z),
        "lower": str(lower),
        "line": vector([alpha, beta]),
        "quotient": vector([d, b, c]),
        "upper": str(bound),
    }


def _slope(parts, rows, coeff, raw, proof):
    from .layered import _row

    factor, lo, hi = _row(raw, 3)
    if factor <= 0 or not 0 <= lo <= hi:
        raise ValueError("Проверьте масштаб и границы производной")
    central = factor * (1 + coeff[0]) * _normal(parts)
    cert = _chord(parts, rows, coeff, factor, proof)
    result = {
        "central": str(central),
        "matches": bool(lo <= central <= hi),
        "chord": cert,
        "excluded": bool(cert and Q(cert["upper"]) < lo),
    }
    # This is a new fit using all data. A witness suffices, failure to find
    # one at this finite set of points cannot exclude the model family.
    for t in product((0, -1, 1), repeat=2):
        sample = [(a, 0, m + j * dm, 0) for (a, _, m, dm), j in zip(parts, t, strict=True)]
        bands = []
        for r in rows:
            a, b, c = _terms(sample, r)
            bands.append(Band((b, c), Q(r.lo) - a, Q(r.hi) - a))
        r0 = factor * _normal(sample)
        bands.append(Band((r0, 0), lo - r0, hi - r0))
        region = Region(2, bands, cuts=[((-1, 0), 1), ((0, 1), 1), ((1, -1), 1)])
        if region.point is not None:
            pt = _small(region)
            region.check_point(pt)
            proof.point([(h.row, h.rhs) for h in region.rows], pt)
            result["refit"] = {
                "coefficient": vector(pt),
                "mass": vector(m for _, _, m, _ in sample),
                "slope": str(r0 * (1 + pt[0])),
            }
            break
    return result
