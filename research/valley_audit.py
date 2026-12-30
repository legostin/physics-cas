"""Independent ambient lattice search, polynomial interpolation and radius checks."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod

from sympy import Matrix, Poly, Symbol, diag, eye, zeros

from physics_cas import valley
from physics_cas.radiative_orbits import candidates
from physics_cas.shield_fourier import Group
from physics_cas.valley_lattice import check
from physics_cas.valley_well import evaluate

from .hessian_audit import ZERO, ctx, phases, profiles, trig, val
from .valley_inputs import inputs


def ambient(m, r):
    """All primitive ambient vectors up to sign from compositions of a positive length."""
    for count in range(1, min(r, m) + 1):
        for cuts in combinations(range(1, r + 1), count):
            v = tuple(x - y for x, y in zip(cuts, (0, *cuts[:-1]), strict=True))
            if gcd(*v) != 1:
                continue
            for ix in combinations(range(m), count):
                for signs in product((-1, 1), repeat=count - 1):
                    row = [0] * m
                    for j, c, s in zip(ix, v, (1, *signs), strict=True):
                        row[j] = c * s
                    yield row


def pairing(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def smith(a, l, r, d):
    u = Matrix(l) if l else eye(0)
    v = Matrix(r)
    b = zeros(*a.shape)
    for i, t in enumerate(d):
        b[i, i] = t
    check(abs(u.det()) == abs(v.det()) == 1)
    check(abs_matrix(u * a * v) == abs_matrix(b))


def abs_matrix(m):
    return m.applyfunc(abs)


@lru_cache(maxsize=64)
def brute(w, degree):
    all_rows = 0
    out = []
    cols = tuple(zip(*w, strict=True))
    for k in ambient(len(w), degree):
        all_rows += 1
        if all(pairing(k, t) == 0 for t in cols):
            out.append(k)
    return all_rows, sorted(out, key=lambda t: (sum(map(abs, t)), tuple(t)))


def lattice(c, degree):
    w = tuple(map(tuple, c["frequencies"]))
    visited, rows = brute(w, degree)
    check(c["relations"] == rows)
    m = len(w)
    smith(Matrix(w).T, c["source_left"], c["source_right"], c["source_diagonal"])
    for s in c["steps"]:
        a = [k for k in rows if sum(map(abs, k)) <= s["degree"]]
        b = c["locks"][: s["retained"]]
        check(len(a) == s["count"] and all(t in a for t in b))
        core = Matrix(b) if b else zeros(0, m)
        d = s["diagonal"]
        smith(core, s["left"], s["right"], d)
        check(len(d) == s["rank"] and prod(d) == s["components"])
        # Smith coordinates test every short row, including those discarded by HNF.
        for k in a:
            u = list(Matrix([k]) * Matrix(s["right"]))
            check(all(u[j] % x == 0 for j, x in enumerate(d)) and not any(u[len(d) :]))
        if "witness" in s:
            z = s["witness"]
            v = list(map(Q, z["turns"]))
            long = z["long"]
            check(all(pairing(v, t) % 1 == 0 for t in a))
            check(all(pairing(long, f) == 0 for f in zip(*w, strict=True)))
            check(0 < pairing(v, long) % 1 == Q(z["angle"]))
    return visited


@lru_cache(maxsize=12)
def vandermonde(d):
    return Matrix([[x**j for j in range(d + 1)] for x in range(d + 1)]).inv()


def coefficients(model, v):
    """Full polynomial on the affine line, including odd powers."""
    d = model["degree"]
    values = []
    for t in range(d + 1):
        z = [(Q(1 + t * x), Q(t * y)) for x, y in zip(v[::2], v[1::2], strict=True)]
        values.append(Q(evaluate(model, z, [0] * model["complement"])["total"]))
    return tuple(map(Q, vandermonde(d) * Matrix(values)))


def spectrum(z):
    n = 2 * z["planes"]
    directions = [[int(i == j) for j in range(n)] for i in range(n)]
    h = zeros(n)
    for i, v in enumerate(directions):
        row = coefficients(z, v)
        check(row[0] == row[1] == 0)
        h[i, i] = 2 * row[2]
    for i, j in combinations(range(n), 2):
        v = [int(k in (i, j)) for k in range(n)]
        q = coefficients(z, v)[2]
        h[i, j] = h[j, i] = q - (h[i, i] + h[j, j]) / 2
        check((i - j) % 2 == 0 or h[i, j] == 0)
    r = diag(*(Q(x) for x in z["radii_sq"] for _ in range(2)))
    q = r.inv() * h
    b = z["spectrum"]
    lo, hi = map(Q, b["normal"])
    x = Symbol("x")
    p = Poly((-q).charpoly(x).as_expr(), x)
    p, u = p.div(Poly(x ** z["zero"], x))
    check(u.is_zero and p.eval(0) != 0 and n - h.rank() == z["zero"])
    # All roots are real by diagonal similarity to the symmetric Hessian.
    check(all(t >= 0 for t in p.shift(-lo).all_coeffs()))
    check(all(t >= 0 for t in (q - hi * eye(n)).charpoly(x).all_coeffs()))
    if "eigenvalues" in b:
        a = prod((x + Q(v["value"])) ** v["count"] for v in b["eigenvalues"])
        check(Poly(a, x) == p * Poly((x + 1) ** z["complement"], x))
    v = [u for w in z["curve"]["rates"] for u in (0, Q(w))]
    h0 = coefficients(z, v)
    check(not any(h0[:4]) and h0[4] == Q(z["curve"]["leading"]) > 0)
    return n * (n + 1) // 2 + 1


def direct(blocks, scale, x, y):
    out = []
    for b in blocks:
        amp = scale**b.weight * ctx.sqrt(val(b.a) - val(b.b) * scale**2)
        for i, j in phases(b.group.record()):
            total = ctx.zero
            for u, v, h, k, c in b.terms:
                a = h * (i + b.shift[0]) + k * (j + b.shift[1]) + u * x + v * y
                total += val(c) * trig(a % 1)[0]
            out.append(amp * total)
    return out


def close(a, b):
    check(len(a) == len(b) and max(abs(x - y) for x, y in zip(a, b, strict=True)) < ZERO)


def sample(s, blocks, scale, group):
    p = s["chart"]
    n = p["radii"]
    x, y = Q(1, 31), Q(-1, 37)
    original = direct(blocks, scale, x, y)
    r = [ctx.zero] * n
    for b in p["center"]:
        for i in range(b["start"], b["start"] + b["count"]):
            r[i] = val(b["value"])
    basis = []
    for z in p["planes"]:
        h = ctx.sqrt(2 / val(z["count"]))
        u, v = z["wave"]
        vectors = [[ctx.zero] * n for _ in range(2)]
        for j, t in enumerate(z["turns"], z["start"]):
            a, b = trig(Q(t))
            vectors[0][j] = h * a
            vectors[1][j] = -h * b
        for col, c in zip(vectors, trig((u * x + v * y) % 1), strict=True):
            basis.append(col)
            for j, b in enumerate(col):
                r[j] += b * ctx.sqrt(val(z["radius_sq"])) * c
    close(r, original)
    for i, u in enumerate(basis):
        check(abs(sum(u)) < ZERO)
        close([pairing(u, w) for w in basis], [int(i == j) for j in range(len(basis))])
    origin = [q for col in profiles([b.record() for b in blocks], scale) for q in col]
    inv = s["actions"]["inversion"]
    pairs = []
    for i, j in enumerate(inv):
        if i >= j:
            continue
        pairs.append([i, j])
        a, b = origin[i], origin[j]
        check(abs(a[0] - b[0]) < ZERO and max(abs(a[1]), abs(a[2])) > ZERO)
        check(max(abs(a[k] + b[k]) for k in (1, 2)) < ZERO)
    check(pairs == [v["pair"] for v in s["swaps"]["pairs"]])
    close(direct(blocks, scale, -x, -y), [r[j] for j in inv])
    maps = s["actions"]["translations"]
    for t, (a, b) in zip(maps, phases(group.record()), strict=True):
        close(direct(blocks, scale, x + a, y + b), [r[j] for j in t])
    total = set(map(tuple, maps)) | {tuple(t[j] for j in inv) for t in maps}
    check(len(total) == 20)
    for a in total:
        for b in total:
            check(tuple(a[j] for j in b) in total)


def groups(spec):
    out = []
    scale = val(spec["scale"])
    for scheme in ([10, 1, 4], [10, 1, 6], [5, 2, 2], [5, 2, 3]):
        g = Group.parse(scheme)
        runs = valley.study(spec | {"scheme": scheme})
        items = list(candidates(g, spec["extra"], spec["winding"], None))
        f = runs["forms"]
        floors = Counter()
        counts = Counter()
        for (info, blocks), s in zip(items, runs["samples"], strict=True):
            check(s["id"] == info["id"])
            sample(s, blocks, scale, g)
            z = f[s["form"]]
            counts[str(z["classification"]["degree"])] += 1
            floors[str(s["swaps"]["extra_floor"])] += 1
            w = z["well"]
            check(w["zero"] == 2 and w["massive"] == s["chart"]["radii"] - 3)
            b = w["spectrum"]
            check(b["angular"] == ["1", "1"] and Q(b["normal"][1]) <= 2)
            check("eigenvalues" in b and b["normal"][0] == "1")
        check(counts == runs["counts"] == {"4": 48, "6": 16})
        check(floors == {"4": 4, "5": 8, "6": 34, "7": 18})
        out.append(
            {
                "scheme": scheme,
                "orders": dict(counts),
                "zero_floor": dict(floors),
                "profiles": len(items),
                "group_order": runs["symmetry"]["order"],
            }
        )
    return out


def audit(results):
    all_shapes = set()
    all_models = set()
    tests = 0
    paths = 0
    for key in inputs():
        report = results[key]
        d = report["input"]["degree"]
        for row in report.get("forms", [report]):
            c = row["classification"]
            z = row["well"]
            key1 = (tuple(map(tuple, c["frequencies"])), d)
            if key1 not in all_shapes:
                tests += lattice(c, d)
                all_shapes.add(key1)
            key2 = key1 + (tuple(z["radii_sq"]), z["complement"], tuple(z["curve"]["rates"]))
            if key2 not in all_models:
                paths += spectrum(z)
                all_models.add(key2)
    return {
        "searches": len(all_shapes),
        "primitive_vectors": tests,
        "models": len(all_models),
        "lines": paths,
        "groups": groups(results["all"]["input"]),
        "decimal_places": ctx.dps,
        "threshold": "1e-92",
        "probe_before": results["index"]["probe"],
        "probe_after": results["gap"]["probe"],
    }
