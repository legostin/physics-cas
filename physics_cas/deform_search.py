"""Find a separating probe, or invert interval data on a finite velocity grid."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, lcm, prod

from .casimir_shells import check, constant, relative, spectrum, upper
from .deform_bounds import cauchy, coefficient, quotient
from .evolve_model import point
from .levels_models import number
from .radiative import interval
from .twins_sign import partitions
from .vacuum_series import Box


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def integer_rows(left, right):
    check(
        isinstance(left, list) and isinstance(right, list) and 1 <= len(left) == len(right) <= 128
    )
    check(isinstance(left[0], list) and 1 <= len(left[0]) <= 16)
    d = len(left[0])
    raw = []
    den = 1
    for v in left + right:
        check(isinstance(v, list) and len(v) == d)
        row = tuple(map(number, v))
        for a in row:
            den = lcm(den, a.denominator)
            check(den < 2**22)
        raw.append(row)
    rows = [tuple(int(t * den) for t in v) for v in raw]
    check(all(abs(t) < 2**22 for row in rows for t in row))
    return den, rows[: len(left)], rows[len(left) :]


def compare(left, right, through):
    """Signed multiset of velocity vectors. No tensor products are materialized."""
    den, a, b = integer_rows(left, right)
    n = len(a)
    check(type(through) is int and 1 <= through <= n)
    counts = Counter(a)
    counts.subtract(b)
    rows = sorted((v, k) for v, k in counts.items() if k)
    out = {
        "n": n,
        "fields": len(a[0]),
        "denominator": den,
        "rows": [[list(x), w] for x, w in rows],
        "squared": [],
    }
    if not rows:
        return out | {"status": "permutation"}
    gram = [[dot(x, y) for y, _ in rows] for x, _ in rows]
    weights = [w for _, w in rows]
    powers = [[1] * len(rows) for _ in rows]
    for k in range(1, through + 1):
        for g, p in zip(gram, powers, strict=True):
            for j, x in enumerate(g):
                p[j] *= x
        values = [dot(weights, v) for v in powers]
        score = dot(values, weights)
        check(score >= 0)
        out["squared"].append(str(Q(score, den ** (2 * k))))
        if score == 0:
            check(not any(values))
            continue
        # Normalize the probe by its largest entry, with positive first
        # nonzero component. In a single field this always returns +1.
        norm = [max(map(abs, x)) for x, _ in rows]
        i = max(range(len(values)), key=lambda j: Q(abs(values[j]), max(1, norm[j]) ** k))
        axis = rows[i][0]
        scale = norm[i] if next(x for x in axis if x) > 0 else -norm[i]
        delta = Q(values[i], (den * scale) ** k)
        c = coefficient(n, k)
        gap = relative(interval(c["response"]).scale(delta))
        check(gap.lo * gap.hi > 0)
        return out | {
            "status": "distinct",
            "degree": k,
            "axis": [str(Q(t, scale)) for t in axis],
            "difference": str(delta),
            "projected": [[str(Q(dot(axis, t), den * scale)) for t in data] for data in (a, b)],
            "coefficient": c,
            "gap": gap.record(),
        }
    check(through < n)
    return out | {"status": "unresolved"}


@lru_cache(maxsize=128)
def basis(n, cut, k):
    """Coefficient multiplying each product of power sums, before the volume factor."""
    return tuple(
        (p, constant(n, cut, p).scale(Q(1, prod(factorial(j) for j in Counter(p).values()))))
        for p in partitions(k)
    )


@lru_cache(maxsize=128)
def tail(n, cut, k):
    radius, e, _ = cauchy(n, k)
    return upper(spectrum(n, cut)[1] * e / radius**k)


@lru_cache(maxsize=8192)
def term(n, cut, moments):
    k = len(moments)
    total = point(Q(0))
    for p, value in basis(n, cut, k):
        total += value.scale(prod(moments[j - 1] for j in p))
    return total


@lru_cache(maxsize=8192)
def response(n, cut, moments):
    """[t^m] exp(p_1 t) F(tv)/F(0). Use the exact scaling identity at order one."""
    m = len(moments)
    a = moments[0]
    first = a**m / factorial(m) - Q(n + 4, n) * a**m / factorial(m - 1)
    if m == 1:
        return point(first), point(Q(0)), Q(0), first
    base, remote = spectrum(n, cut)
    value = point(Q(0))
    error = Q(0)
    for k in range(2, m + 1):
        d = a ** (m - k) / factorial(m - k)
        value += term(n, cut, moments[:k]).scale(d)
        error += abs(d) * tail(n, cut, k)
    total = point(first) + quotient(value + Box(-error, error), Box(base.lo, base.hi + remote))
    return relative(total), value, error, first


def grid(n, q, cut, m):
    check(all(type(v) is int for v in (n, q, cut, m)))
    check(1 <= m <= n <= 10 and 1 <= q <= 128 and n <= cut <= 192)


def measure(values, q, cut, through):
    check(isinstance(values, list))
    n = len(values)
    grid(n, q, cut, through)
    check(all(type(v) is int and -q <= v <= q for v in values))
    finite, rem = spectrum(n, cut)
    data, rows = [], []
    p = ()
    for k in range(1, through + 1):
        p += (Q(sum(i**k for i in values), q**k),)
        coef, a, err, fixed = response(n, cut, p)
        data.append(coef.record())
        rows.append(
            {"moment": str(p[-1]), "value": a.record(), "error": str(err), "fixed": str(fixed)}
        )
    return {
        "n": n,
        "ratios": data,
        "expansion": rows,
        "mass": [str(finite.lo), str(finite.hi + rem)],
        "status": "predicted",
    }


def overlaps(a, b):
    return a.lo <= b.hi and b.lo <= a.hi


def recover(n, q, data, cut, *, show=10):
    """Test all unordered grid points. The inverse takes no hidden target velocities."""
    check(isinstance(data, list))
    grid(n, q, cut, len(data))
    check(type(show) is int and 1 <= show <= 64)
    count = comb(2 * q + n, n)
    check(count <= 120000, "Слишком большая сетка для полного перебора")
    readings = list(map(interval, data))
    rows = [(v, ()) for v in combinations_with_replacement(range(-q, q + 1), n)]
    history = []
    for k, b in enumerate(readings, 1):
        # Rational power sums are the keys. Within one key the exact response agrees.
        groups = {}
        qk = q**k
        for v, p in rows:
            key = p + (Q(sum(x**k for x in v), qk),)
            groups.setdefault(key, []).append(v)
        new = []
        below, above = [], []
        enclosed = 0
        for p, vs in groups.items():
            z = response(n, cut, p)[0]
            if not overlaps(z, b):
                if z.hi < b.lo:
                    below.append(z.hi)
                else:
                    above.append(z.lo)
                continue
            if b.lo <= z.lo and z.hi <= b.hi:
                enclosed += len(vs)
            new.extend((v, p) for v in vs)
        history.append(
            {
                "order": k,
                "start": len(rows),
                "groups": len(groups),
                "remaining": len(new),
                "inside": enclosed,
                "below": str(max(below)) if below else None,
                "above": str(min(above)) if above else None,
            }
        )
        rows = new
        if not rows:
            break
    hits = []
    count_full = 0
    for v, p in rows:
        test = [response(n, cut, p[:i])[0] for i in range(1, len(p) + 1)]
        full = all(b.lo <= c.lo and c.hi <= b.hi for b, c in zip(readings, test, strict=True))
        count_full += int(full)
        if len(hits) < show:
            hits.append(
                {
                    "values": list(v),
                    "moments": list(map(str, p)),
                    "predicted": [c.record() for c in test],
                    "inside": full,
                }
            )
    status = (
        "excluded"
        if not rows
        else "identified"
        if len(rows) == count_full == 1
        else "multiple"
        if count_full >= 2
        else "open"
    )
    return {
        "status": status,
        "total": count,
        "history": history,
        "count": len(rows),
        "inside": count_full,
        "sample": hits,
    }
