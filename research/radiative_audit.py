"""Construct groups by pairs of generators and independently integrate the heat kernel."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from physics_cas.casimir_shells import check

from .casimir_audit import det, matter
from .casimir_heat import CTX, hessian
from .radiative_inputs import SERIES


def nodes(descriptor):
    a, b, k = descriptor
    return frozenset((Q(i, a), (Q(i * k, a * b) + Q(j, b)) % 1) for i in range(a) for j in range(b))


@lru_cache(maxsize=1)
def subgroups():
    """Brute force on two generators in (Z/p)^2, without triangular normal form."""
    result = set()
    for p in range(5, 11):
        lines = {
            frozenset((i * x % p, i * y % p) for i in range(p))
            for x, y in product(range(p), repeat=2)
        }
        for u, v in product(lines, repeat=2):
            group = {((i + x) % p, (j + y) % p) for (i, j), (x, y) in product(u, v)}
            if len(group) != p:
                continue
            modes = ((2, 0), (0, 2), (1, 1), (1, -1))
            if all(any((x * a + y * b) % p for x, y in group) for a, b in modes):
                result.add(frozenset((Q(i, p), Q(j, p)) for i, j in group))
    return result


def designs(group):
    result = set()
    for x, y, u, v in product(range(1, 3), range(3), range(-2, 1), range(1, 3)):
        if x * u + y * v:
            continue
        image = {((a * x + b * y) % 1, (a * u + b * v) % 1) for a, b in group}
        for h in subgroups():
            if image <= h:
                result.add(((x, y), (u, v), h))
        for p, q in product(range(3, 8), repeat=2):
            if p + q <= 10 and all((a * p) % 1 == (b * q) % 1 == 0 for a, b in image):
                result.add(((x, y), (u, v), (p, q)))
    return result


def cosets(report):
    found = defaultdict(set)
    for row in report["rows"]:
        orbit = row["orbit"]
        shape = tuple(orbit) if len(orbit) == 2 else nodes(orbit)
        key = (*map(tuple, row["waves"]), shape)
        offsets = []
        for b in row["blocks"][1:]:
            i, j = map(Q, b.get("shift", [0, 0]))
            offsets.append({((a + i) % 1, (c + j) % 1) for a, c in nodes(b["scheme"])})
        if len(offsets) == 2:
            pts = frozenset((i, j) for (i, _), (_, j) in product(*offsets))
        else:
            pts = frozenset(offsets[0])
        check(all(((-i) % 1, (-j) % 1) in pts for i, j in pts))
        check(all(not (pts & old) for old in found[key]))
        found[key].add(pts)
    check(found.keys() == designs(nodes(report["input"]["source"]["scheme"])))
    check(all(len(v) == 4 for v in found.values()))
    return len(found)


def inside(row, v, lam):
    lo, hi = map(CTX.mpf, row["curvature"])
    if lo == hi == 0:
        check(abs(v) < CTX.mpf("1e-40"))
        return
    check(lo <= v / lam ** row["order"] <= hi, "Прямая производная вышла за интервал")


def integrate(z, row):
    f = CTX.mpf
    spec = z["input"]
    lam = f(spec["scale"][1])
    values = []
    for size in (52, 72):
        u, v, a, b, c = hessian(row["blocks"], lam**2, size=size)
        check(max(abs(u), abs(v)) < f("1e-44"))
        values.append((a, b, c))
    for left, right in zip(*values, strict=True):
        check(abs(left - right) < max(abs(right), lam**5) * f("1e-13"))
    for t in row["loop"]:
        m, n = t["direction"][:2]
        x, y = t["direction"][-2:]
        inside(t, m * x * a + (m * y + n * x) * b + n * y * c, lam)
    base = (a + 2 * b + c, c - a, a - 2 * b + c)
    for weight in spec["weight"]:
        g = spec["source"]["scheme"]
        extra = matter(g, -6 if g[0] == 10 else 6, lam**2)
        total = [t * spec["sign"] + f(weight) * w for t, w in zip(base, extra, strict=True)]
        s = row["total"]
        for t, w in zip(s["entries"], total, strict=True):
            inside(t, w, lam)
        inside({"order": s["det_order"], "curvature": s["determinant"]}, det(total), lam)
    return [CTX.nstr(t, 15) for t in base]


def audit(results):
    counts = {k: cosets(results["find" + k]) for k in SERIES}
    samples = {}
    for k in [
        "findscan0",
        "findscan1",
        "findflip0",
        "findflip1",
        "three",
        "four",
        "heavyThree",
        "heavyFour",
        "heavyTen",
    ]:
        z = results[k]
        keep = z["rows"] if k == "findscan0" or len(z["rows"]) == 1 else z["rows"][::13]
        samples[k] = [{"id": row["id"], "jet": integrate(z, row)} for row in keep]
    return {"designs": counts, "samples": samples}
