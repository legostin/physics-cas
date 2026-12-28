"""Independent charge arithmetic and planar separation of the catalog ratios."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm

from physics_cas.assay_data import check

from .assay_inputs import BOXES
from .calibrate_inputs import ISOTOPES, U


def isotope(z, a, m):
    # Recompute the rounded cube root by integer bisection.
    lo, hi = 0, 10**8
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if a * mid**3 <= 10**24:
            lo = mid
        else:
            hi = mid
    n = hi if a * (2 * lo + 1) ** 3 < 8 * 10**24 else lo
    s = Q(n, 10**8)
    f = 931 * a / (U * Q(m))
    r = Q(z, a)
    c = (z - 1) * r * s
    return tuple(
        f * v / 100000
        for v in (
            -9300 + 3600 * s + 2000 * (1 - 2 * r) ** 2 + 14 * c - 55 * r - 170 * (1 - 2 * r),
            14 - 82 * r - 77 * c,
            -4500,
            3600 * s,
            2000 * (1 - 2 * r) ** 2,
            14 * c,
        )
    )


def rebuild():
    basis = {}
    for k, (z, rows) in ISOTOPES.items():
        values = [(Q(m) * Q(y), isotope(z, a, m)) for a, m, y in rows]
        total = sum(u for u, _ in values)
        d = [sum(u * v[j] for u, v in values) / total for j in range(6)]
        d[0] += 1
        basis[k] = d
    return basis


def readings(k, d):
    val = {}
    for name, v in d.items():
        val[name] = v[0] + sum(v[j + 1] * t for j, t in enumerate(k))
    val["TA6V"] = (90 * val["Ti"] + 6 * val["Al"] + 4 * val["V"]) / 100
    val["PtRh"] = (90 * val["Pt"] + 10 * val["Rh"]) / 100
    return val


def table(key, basis):
    width = BOXES["wide" if key in ("noBe", "three") else key]
    n = 5 if key in ("fixed", "fixedWide") else 7
    data = []
    for s in (-1, 1):
        vals = []
        for x in sorted({Q(s, n), Q(s, 5)}):
            for row in product(*(sorted({Q(w, 100), -Q(w, 100)}) for w in width)):
                values = readings((x, *row), basis)
                ref = values["TA6V"] - values["PtRh"]
                check(ref > 0)
                vals.append((ref, values))
        data.append(vals)
    return data


def test_plans(key, z, d):
    if key == "noBe":
        d = {k: v for k, v in d.items() if k != "Be"}
    check(z["input"]["basis"] == {k: list(map(str, v)) for k, v in d.items()})
    rows = table(key, d)
    for k, r in z["designs"].items():
        # Read the mass fractions of the two bodies, without using the solver's edges.
        w = r["pair"]
        check(
            all(sum(map(Q, c.values())) == 1 and min(map(Q, c.values())) >= 0 for c in w.values())
        )

        def charge(a, v, w=w):
            return sum(Q(t) * v[i] for i, t in w[a].items())

        extremes = []
        for s, group in zip((-1, 1), rows, strict=True):
            extremes.append(
                min(
                    s * (charge("A", v) - charge("B", v)) / (1 if k == "raw" else ref)
                    for ref, v in group
                )
            )
        check(min(extremes) >= 0)
        check((sum(extremes) if k == "gap" else min(extremes)) == Q(r["value"]))
    for r in z["pairs"]:
        i, j = r["pair"]
        for k, group in zip(("left", "right"), rows, strict=True):
            y = [(v[i] - v[j]) / ref for ref, v in group]
            check(list(map(Q, r["ratios"][k])) == [min(y), max(y)])
    b = z["designs"]["raw"]["bias"]
    check(b["stable"])
    matching = []
    for k in ("left", "right"):
        u = b[k]
        x = list(map(Q, u["point"]))
        for t, (l, h) in zip(x, z["input"][k], strict=True):
            check(Q(l) <= t <= Q(h))
        corr = dict(zip(z["names"], map(Q, u["offsets"]), strict=True))
        check(max(map(abs, corr.values())) == Q(b["radius"]))
        r = readings(x, d)
        matching.append({i: (r[i] + corr[i]) * Q(u["amplitude"]) for i in d})
    a, b = matching
    check(all(a[i] - a[j] == b[i] - b[j] for i, j in combinations(d, 2)))
    return rows


def det(a, b, c):
    x, y, z = a
    u, v, w = b
    r, s, t = c
    return (x * v - u * y) * t + (y * w - v * z) * r + (z * u - w * x) * s


def hull(points):
    def side(p):
        a = []
        for x in p:
            while len(a) >= 2 and det(a[-2], a[-1], x) <= 0:
                a.pop()
            a.append(x)
        return a[:-1]

    p = sorted(set(points), key=lambda t: (Q(t[0], t[2]), Q(t[1], t[2])))
    return side(p) + side(reversed(p)) if len(p) > 1 else p


def strict(a, b):
    # Closed sets. A contact on an edge is not a strict separator.
    for n in (0, 1):
        if max(Q(k[n], k[2]) for k in a) < min(Q(k[n], k[2]) for k in b):
            return True
    return any(all(det(p, q, k) < 0 for k in b) for p, q in zip(a, a[1:] + a[:1], strict=True))


def reduced(x, y):
    z = lcm(x.denominator, y.denominator)
    a, b = int(x * z), int(y * z)
    d = gcd(a, b, z)
    return a // d, b // d, z // d


def polygons(rows):
    keys = [k for k in combinations(sorted(rows[0][0][1]), 2) if set(k) != {"TA6V", "PtRh"}]
    cloud = [{(i, j): [(v[i] - v[j]) / ref for ref, v in group] for i, j in keys} for group in rows]
    accepted = []
    shapes = {}
    for i, j in combinations(keys, 2):
        a, b = [hull([reduced(x, y) for x, y in zip(d[i], d[j], strict=True)]) for d in cloud]
        ok = strict(a, b) or strict(b, a)
        if ok:
            accepted.append([list(i), list(j)])
        if (i, j) == (("Al", "Be"), ("Rh", "TA6V")):
            shapes = {
                k: [[str(Q(x, z)), str(Q(y, z))] for x, y, z in h]
                for k, h in (("left", a), ("right", b))
            }
    return accepted, shapes


def audit(results):
    base = rebuild()
    count = 0
    for k in [*BOXES, "noBe"]:
        rows = test_plans(k, results[k], base)
        count += sum(map(len, rows))
        if k == "wide":
            accepted, shapes = polygons(rows)
    check(results["wide"]["separated"] == 0)
    tri = results["three"]["triples"]
    check(len(accepted) == tri["separated"] == 71 and tri["count"] == 351)
    check(tri["pairs"][1:] in accepted and tri["optimal"] == 1)
    return {"parameter_points": count, "separated": accepted, "best_hulls": shapes}
