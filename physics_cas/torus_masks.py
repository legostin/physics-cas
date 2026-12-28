"""Exact products of radii for gauge kinetic functions on a finite orbit."""

from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd

from .shield_fourier import cyclotomic


def check(ok, message="Проверьте модель тороидальной редукции"):
    if not ok:
        raise ValueError(message)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


@lru_cache(maxsize=32)
def powers(n):
    """The reduced polynomials of 1, zeta, ..., zeta^(n-1)."""
    f = cyclotomic(n)
    check(f[-1] == 1)
    a = (1,) + (0,) * (len(f) - 2)
    out = []
    for _ in range(n):
        out.append(a)
        a = sub((0, *a[:-1]), tuple(a[-1] * c for c in f[:-1]))
    check(a == out[0])
    return tuple(out)


def phases(group):
    n = group.order
    table = powers(n)
    return tuple(table[int(x * n)] + table[int(y * n)] for x, y in group.nodes())


def translated(group, indices, t):
    """Translate a visible subset by a sector shift."""
    nodes = group.nodes()
    u, v = nodes[t]
    lookup = {p: i for i, p in enumerate(nodes)}
    return sorted(lookup[((nodes[i][0] + u) % 1, (nodes[i][1] + v) % 1)] for i in indices)


@dataclass(frozen=True)
class Count:
    count: int
    subset: tuple


def insert(d, key, num, indices):
    if key in d:
        v = d[key]
        num += v.count
        indices = min(indices, v.subset, key=lambda z: (len(z), z))
    d[key] = Count(num, indices)


def partial(cols, indices):
    """Aggregate identical sums but keep a shortest labeled witness."""
    d = {(0,) * len(cols[0]): Count(1, ())}
    for i in indices:
        e = d.copy()
        for v, r in d.items():
            insert(e, add(v, cols[i]), r.count, (*r.subset, i))
        d = e
    return d


def automorphism(group):
    # An automorphism fixes a rational number. If it sends every first
    # phase to the corresponding second phase it forbids opposite targets,
    # even for arbitrary rational charges on the active radii.
    n = group.order
    for k in range(1, n):
        if gcd(k, n) == 1 and all((k * x - y) % 1 == 0 for x, y in group.nodes()):
            return k
    return None


def solve(group, include):
    check(type(include) is bool)
    return deepcopy(_solve(group, include))


@lru_cache(maxsize=128)
def _solve(group, include):
    n = group.order
    check(2 <= n <= 32)
    v = phases(group)
    start = int(include)
    split = (n + start) // 2
    a = partial(v, range(start, split))
    b = partial(v, range(split, n))
    u = powers(n)[0]
    witness = automorphism(group)
    out = {}
    for sign in (1, -1):
        target = tuple(sign * t for t in u) + tuple(-sign * t for t in u)
        wanted = sub(target, v[0]) if include else target
        best = {}
        for p, left in a.items():
            right = b.get(sub(wanted, p))
            if right:
                indices = tuple(range(start)) + left.subset + right.subset
                insert(best, sign, left.count * right.count, indices)
        z = best.get(sign, Count(0, ()))
        check(not witness or not z.count)
        if z.count:
            for k in range(n):
                mask = translated(group, z.subset, k)
                check(not include or k in mask)
                total = tuple(map(sum, zip(*(v[j] for j in mask), strict=True)))
                x, y = v[k][: len(u)], v[k][len(u) :]
                check(total == tuple(sign * t for t in x) + tuple(-sign * t for t in y))
        out[str(sign)] = {"count": z.count, "subset": list(z.subset)}
    integer_result = integer(group)
    if integer_result["kind"] in ("odd", "conjugate"):
        check(not any(x["count"] for x in out.values()))
    return {
        "masks": out,
        "integer": integer_result,
        "searched": 2 ** (n - start),
        "distinct": [len(a), len(b)],
        "cyclotomic": list(cyclotomic(n)),
    }


def horizontal(group, p):
    """Multiplicity-p sum with phase values (p,0) on the two angles."""
    z = {k: i for i, k in enumerate(group.nodes())}
    w = [0] * group.order
    # If only the horizontal subgroup is present, subtract its
    # (0,p) from p copies of the identity.
    if (0, Q(1, p)) in z:
        for j in range(p):
            w[z[0, Q(j, p)]] += 1
    else:
        w[0] = p
        for j in range(p):
            w[z[Q(j, p), 0]] -= 1
    return w


def integer(group):
    """Exact unrestricted integer-exponent criterion, separate from Boolean wraps."""
    n = group.order
    nodes = group.nodes()
    a = sum(x == 0 for x, _ in nodes)
    b = sum(y == 0 for _, y in nodes)
    d = a * b
    check(n % d == 0)
    data = {"kernels": [a, b], "product": d}
    u = powers(n)[0]
    if d % 2 == 0:
        w = [0] * n
        k = (0, Q(1, 2))
        if k in nodes:
            w[nodes.index(k)] = 1
        else:
            w[nodes.index(k[::-1])] = -1
        data["kind"] = "half"
    elif d == 1:
        k = automorphism(group)
        check(k is not None)
        return data | {"kind": "conjugate", "unit": k}
    else:
        p = next(t for t in range(3, d + 1, 2) if d % t == 0)
        h = d
        while h % p == 0:
            h //= p
        if h == 1:
            # Collapse the p-primary phases. In F_p[X]/Phi_m, the
            # Nth cyclotomic relation still holds, and 1 differs from -1.
            m = n
            while m % p == 0:
                m //= p
            v = powers(m)
            k = next(
                t
                for t in range(1, n)
                if gcd(n, t) == 1 and all((y - t * x) * n % m == 0 for x, y in nodes)
            )
            z = [
                sum(coef * v[i % m][j] for i, coef in enumerate(cyclotomic(n))) % p
                for j in range(len(v[0]))
            ]
            check(not any(z))
            return data | {"kind": "odd", "prime": p, "period": m, "unit": k}
        q = next(t for t in range(3, h + 1, 2) if h % t == 0)
        l = pow(p, -1, q)
        r = (1 - p * l) // q
        check(p * l + q * r == 1)
        w = [
            2 * (l * s + r * t)
            for s, t in zip(horizontal(group, p), horizontal(group, q), strict=True)
        ]
        w[0] -= 1
        data.update(kind="coprime", primes=[p, q], coefficients=[l, r])
    total = tuple(
        sum(t * a for t, a in zip(w, row, strict=True)) for row in zip(*phases(group), strict=True)
    )
    check(total == u + tuple(-t for t in u))
    return data | {"positive": w}
