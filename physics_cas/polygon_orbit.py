"""Find pairs of regular polygons and test the whole permutation orbit of a mask."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, gcd

from .torus_masks import powers, translated


def check(ok, message="Проверьте схему, набор окружностей и параметры режима polygon"):
    if not ok:
        raise ValueError(message)


def identify(group):
    """P and Q may be interchanged, and Q may be reflected."""
    n = group.order
    if n % 2 or n // 2 < 3 or n % 4 == 0:
        return None
    m = n // 2
    for swap in (False, True):
        for sign in (1, -1):
            pairs = [(y, x) if swap else (x, y) for x, y in group.nodes()]
            index = {(x, (sign * y) % 1): i for i, (x, y) in enumerate(pairs)}
            rings = [
                [index.get(((Q(h, 2) + Q(j, m)) % 1, -Q(j, m) % 1)) for j in range(m)]
                for h in range(2)
            ]
            if None not in rings[0] + rings[1]:
                check(sorted(rings[0] + rings[1]) == list(range(n)))
                return {"sides": m, "swap": swap, "reflect": sign, "rings": rings}
    return None


def product(u, v):
    """Cyclic convolution of phase counts."""
    m = len(u)
    return [sum(c * v[(k - i) % m] for i, c in enumerate(u)) for k in range(m)]


def witness(parts):
    """Mixed derivative at the origin of the m-th power of the sum on this mask."""
    m = len(parts[0])
    coeff = [0] * m
    for x, y in (parts, parts[::-1]):
        a = y
        for _ in range(m - 1):
            a = product(a, x)
        for j in range(m):
            coeff[j] += a[j] + a[-j]
    basis = powers(m)
    values = [
        sum(a * b for a, b in zip(coeff, col, strict=True)) for col in zip(*basis, strict=True)
    ]
    return [str(Q(c * m * m, 2 ** (m + 1))) for c in values]


def moment(parts):
    """The m-th degree response p_1 p_(m-1) uses a different character product."""
    x, y = parts
    m = len(x)
    corr = product(x, [y[-j] for j in range(m)])
    pair = [c + corr[-j] for j, c in enumerate(corr)]
    v = [sum(a * b for a, b in zip(pair, col, strict=True)) for col in zip(*powers(m), strict=True)]
    return pair, [str(Q(m * c, 2**m)) for c in v]


def period(mask):
    return next(j for j in range(1, len(mask) + 1) if mask == mask[j:] + mask[:j])


def orbit(group, split, mask):
    copies = Counter(tuple(translated(group, mask, k)) for k in range(group.order))
    check(len(set(copies.values())) == 1)
    part = [[int(i in mask) for i in r] for r in split["rings"]]
    m = split["sides"]
    a, b = map(sum, part)
    size = comb(m, a) * comb(m, b) * (1 if a == b else 2)
    check(len(copies) <= size)
    for indices in copies:
        check(sorted(len(set(indices) & set(r)) for r in split["rings"]) == sorted([a, b]))
    nodes = group.nodes()
    lookup = {v: i for i, v in enumerate(nodes)}
    negative = [lookup[-x % 1, -y % 1] for x, y in nodes]
    even = tuple(sorted(negative[i] for i in mask)) in copies
    c = witness(part)
    corr, mix = moment(part)
    nonzero = any(Q(t) for t in c + mix)
    rot = m // gcd(*map(period, part))
    full = len(copies) == size
    check(not (rot > 1 and nonzero))
    check(not full or rot == m)
    return {
        "mask": list(mask),
        "counts": [a, b],
        "orbit": len(copies),
        "permutations": size,
        "inversion": even,
        "mixed_power": c,
        "degree": m,
        "rotation": rot,
        "correlations": corr,
        "mixed_product": mix,
        "status": "protected" if rot > 1 else "broken" if nonzero else "open",
    }


def hilbert(m, degree):
    """Homogeneous dimensions and ranks after removing the angle-independent term."""
    weights = [2, 4, m, m + 2, 2 * m]
    relations = [2 * m + 4, 4 * m]
    a = [1] + [0] * degree
    for k in weights:
        for i in range(k, degree + 1):
            a[i] += a[i - k]
    for k in relations:
        for i in range(degree, k - 1, -1):
            a[i] -= a[i - k]
    return {
        "weights": weights,
        "relations": relations,
        "dimensions": a,
        "ranks": [z - int(i % 2 == 0) for i, z in enumerate(a)],
        "first_odd_local": [m, 1],
        "leading": str(Q((-1) ** ((m - 1) // 2) * m, 2**m)),
    }
