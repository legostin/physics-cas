"""Balanced binomials and exact normal curvatures for the synthesized minimum orbit."""

from collections import Counter
from fractions import Fraction as Q

from sympy import Matrix, diag, eye

from .valley_lattice import check, length


def split(k):
    """u-v=k, both lengths <= ceil(|k|_1/2). Give each side half of every even part."""
    odd = sum(x % 2 for x in k)
    extra = (odd + 1) // 2
    u = []
    for x in k:
        take = int(bool(x % 2) and extra > 0)
        extra -= take
        u.append((1 if x >= 0 else -1) * (abs(x) // 2 + take))
    v = [x - y for x, y in zip(u, k, strict=True)]
    check(length(u) + length(v) == length(k) and length(v) <= length(u) <= length(v) + 1)
    d = [abs(x) - abs(y) for x, y in zip(u, v, strict=True)]
    check(all(abs(z) <= abs(c) for z, c in zip(d, k, strict=True)))
    return u, v, d


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def row(k, r):
    u, v, d = split(k)
    angular = sum(x * x / y for x, y in zip(k, r, strict=True))
    b = 1 / angular
    radial = sum(x * x / y for x, y in zip(d, r, strict=True))
    check(b > 0 and 0 <= b * radial <= 1)
    return {
        "frequency": k,
        "first": u,
        "second": v,
        "radial": d,
        "degree": 2 * length(u),
        "weight": str(b),
        "radial_norm_sq": str(b * radial),
    }


def matrix(a):
    return [[str(Q(t)) for t in r] for r in a.tolist()]


def gap(rows, r):
    """Use independent phase rows for the lower bound. No irrational eigenvectors."""
    if not rows:
        return {"basis": [], "gram": [], "inverse": [], "angular": None, "normal": ["1", "1"]}
    full = Matrix([z["frequency"] for z in rows])
    ids = list(full.T.rref()[1])
    k = full[ids, :]
    bs = [Q(rows[j]["weight"]) for j in ids]
    gram = diag(*bs) * k * diag(*(1 / v for v in r)) * k.T
    inv = gram.inv()
    check(gram.diagonal() == Matrix([[1] * len(ids)]) and gram * inv == eye(len(ids)))
    lower = 1 / max(sum(abs(Q(x)) for x in y) for y in inv.tolist())
    hi = Q(len(rows))
    upper = max(hi, 1 + sum(Q(t["radial_norm_sq"]) for t in rows))
    check(0 < lower <= 1 <= upper <= 1 + hi)
    return {
        "basis": ids,
        "gram": matrix(gram),
        "inverse": matrix(inv),
        "angular": [str(lower), str(hi)],
        "normal": [str(lower), str(upper)],
    }


def gram(waves, r):
    w = Matrix(waves)
    return matrix(w.T * diag(*r) * w)


def orthogonal(g, rows, r, flat):
    """If both row systems are orthogonal, extract the entire massive spectrum."""
    if len(g["basis"]) != len(rows):
        return
    if rows and Matrix(g["gram"]) != eye(len(rows)):
        return
    for i, a in enumerate(rows):
        for b in rows[:i]:
            if sum(x * y / z for x, y, z in zip(a["radial"], b["radial"], r, strict=True)):
                return
    levels = Counter([Q(1)] * (flat + len(r)))
    levels.update(1 + Q(t["radial_norm_sq"]) for t in rows)
    g["eigenvalues"] = [{"value": str(q), "count": levels[q]} for q in sorted(levels)]
    g["normal"] = ["1", str(max(levels))]
    if rows:
        g["angular"] = ["1", "1"]


def initial(waves, r, rows, direction):
    """The t^4 coefficient of V along a line tangent to the zero orbit."""
    rates = [dot(t, direction) for t in waves]
    squares = [x * x for x in rates]
    base = dot(r, squares)
    bend = dot(r, [x * x for x in squares])
    terms = []
    for lock in rows:
        check(dot(lock["frequency"], rates) == 0)
        terms.append(Q(lock["weight"]) * dot(lock["radial"], squares) ** 2)
    check(bend * sum(r) >= base**2 and bend > 0)
    return {
        "rates": list(map(str, rates)),
        "speed_sq": str(base),
        "bend_sq": str(bend),
        "extra": list(map(str, terms)),
        "leading": str((bend + sum(terms)) / 8),
        "floor": str(base**2 / (8 * sum(r))),
    }


def well(data, r, flat, direction):
    """The unscaled potential has unit radial and complementary stiffness before binomials."""
    m = len(r)
    waves = data["frequencies"]
    d = len(waves[0])
    rows = [row(k, r) for k in data["locks"]]
    level = data["steps"][-1]
    degree = max([4] + [z["degree"] for z in rows])
    check(degree <= level["degree"])
    check(all(dot(z["frequency"], c) == 0 for z in rows for c in zip(*waves, strict=True)))
    g = gap(rows, r)
    orthogonal(g, rows, r, flat)
    check(level["rank"] == len(g["basis"]))
    return {
        "degree": degree,
        "planes": m,
        "complement": flat,
        "dimension": flat + 2 * m,
        "radii_sq": list(map(str, r)),
        "metric": gram(waves, r),
        "radial_weights": [str(x / 8) for x in r],
        "binomials": rows,
        "spectrum": g,
        "zero": m - level["rank"],
        "massive": flat + m + level["rank"],
        "tangent": d,
        "curve": initial(waves, r, rows, direction),
    }


def multiply(a, b):
    x, y = a
    z, t = b
    return x * z - y * t, x * t + y * z


def monomial(k, points):
    a = (Q(1), Q(0))
    for t, (x, y) in zip(k, points, strict=True):
        for _ in range(abs(t)):
            a = multiply(a, (x, y if t > 0 else -y))
    return a


def evaluate(model, points, extra):
    """Exact value in normalized complex coordinates and unscaled orthonormal complement."""
    check(len(points) == model["planes"] and len(extra) == model["complement"])
    radial = sum(
        Q(c) * (x * x + y * y - 1) ** 2
        for c, (x, y) in zip(model["radial_weights"], points, strict=True)
    )
    flat = sum((x * x for x in extra), Q(0)) / 2
    angular = Q(0)
    for term in model["binomials"]:
        x, y = monomial(term["first"], points)
        a, b = monomial(term["second"], points)
        angular += Q(term["weight"]) * ((x - a) ** 2 + (y - b) ** 2) / 2
    return {
        "radial": str(radial),
        "pairs": str(angular),
        "complement": str(flat),
        "total": str(radial + angular + flat),
    }
