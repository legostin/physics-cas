"""Independent endpoint tests, all eight corners, and minimax audit."""

from fractions import Fraction as Q
from itertools import product

from .edges import AXES, check, parse


def physical(params, r):
    e, mu, n = params
    lo, hi = r["first_integer_bounds"]
    check(type(lo) is type(hi) is int and 3 <= lo <= hi)
    # Work from the two integral enclosures, before solving for mu.
    small = Q(391, 3840)
    large = Q(3211, 18432)
    lower = Q(3, 2)
    upper = Q(6000, 3721)

    def possible(j):
        return 3 <= j and upper * mu * (j - 1) >= small

    def enough(j):
        return 3 <= j and lower * mu * (j - 1) >= large

    check(possible(lo) and not possible(lo - 1))
    check(enough(hi) and not enough(hi - 1))
    v = Q(r["rate"])
    check(v == (hi if n is None else n) and Q(r["epsilon"]) == e and Q(r["max_mu"]) == mu)
    check((Q(r["necessary_rate"]) - 1) * upper * min(mu, Q(1, 16)) == small)
    check((Q(r["sufficient_cap_rate"]) - 1) * lower * mu == large)
    check((Q(r["sufficient_above"]) - 1) * 60 == 7 * (16 + e**2))
    if v == 1 or (v - 1) * upper * min(mu, Q(1, 16)) < small:
        check(r["status"] == "excluded" and r["mu_if_matched"] is None)
        check(
            r["reason"]
            == ("unit" if v == 1 else "reality" if (v - 1) * upper < 16 * small else "cap")
        )
        return
    state = (v - 1) * 60 > 7 * (16 + e**2) and (v - 1) * lower * mu >= large
    check(r["status"] == ("certified" if state else "unresolved"))
    check(r["reason"] == ("smooth" if state else "gap"))
    a, b = map(Q, r["mu_if_matched"])
    check(0 < a <= b and upper * a * (v - 1) == small)
    check(b == min(large / (lower * (v - 1)), mu, Q(1, 16)))


def reaches(n, b, strict):
    z = [(n - 2) * r + 2 * q - 2 * p for p, q, r in product(*b)]
    ok = [x > 0 if strict else x >= 0 for x in z]
    return any(ok), all(ok)


def corners(b, strict, w):
    for j, word in enumerate(("possible", "guaranteed")):
        n = w["first_" + word]
        check(type(n) is int and n >= 2)
        check(reaches(n, b, strict)[j] and (n == 2 or not reaches(n - 1, b, strict)[j]))
        z = Q(w[word + "_cut"])
        p, q, r = b[0][j], b[1][1 - j], b[2][1 - j]
        check((z - 2) * r + 2 * q == 2 * p)
        if z >= 2:
            check(reaches(z, b, strict)[j] != strict)
    width = w["first_guaranteed"] - w["first_possible"]
    check(width >= 0)
    return width


def verify(r):
    params = parse(r["input"])
    if r["input"]["mode"] == "wave":
        physical(params, r)
        return
    if r["input"]["mode"] == "enclose":
        from .edges_enclose import enclose

        e, bits, n = params
        peak, box = enclose(e, bits)
        check(Q(r["epsilon"]) == e and r["bits"] == bits and r["cells"] == 2**bits)
        check(tuple(map(Q, r["peak"])) == peak)
        check(tuple(tuple(map(Q, part)) for part in r["normalized_box"]) == box)
        check(0 < peak[0] <= peak[1] and all(a > 0 and a <= b for a, b in box))
        check(box[0][0] > box[1][1])
        lo, hi = map(Q, r["critical_interval"])
        thresholds = [2 + 2 * (p - q) / a for p, q, a in product(*box)]
        check(lo == min(thresholds) and hi == max(thresholds))
        x = Q(r["rate"])
        check(x == (n if n is not None else 3))
        expected = (
            "below" if x < min(thresholds) else "above" if x > max(thresholds) else "unresolved"
        )
        check(expected == r["status"])
        return
    b, strict, n = params
    check(tuple(tuple(map(Q, pair)) for pair in r["box"]) == b and r["strict"] is strict)
    width = corners(b, strict, r)
    z = Q(r["rate"])
    check(z == (r["first_guaranteed"] if n is None else n))
    some, every = reaches(z, b, strict)
    check(r["status"] == ("guaranteed" if every else "possible" if some else "excluded"))
    seen = []
    for row in r["halvings"]:
        name = row["axis"]
        j = AXES.index(name)
        t = Q(row["midpoint"])
        l, u = b[j]
        check(l < t < u and t - l == u - t)
        counts = []
        for record, extent in zip(row["outcomes"], [(l, t), (t, u)], strict=True):
            child = list(b)
            child[j] = extent
            counts.append(corners(child, strict, record))
        check(width >= max(counts) == row["worst"] and sum(counts) == row["sum"])
        seen.append((max(counts), sum(counts), name))
    check(
        [v[2] for v in seen]
        == [k for k, (l, u) in zip(AXES, b, strict=True) if l < u and width > 0]
    )
    winner = min(seen) if seen else None
    check(r["recommended"] == (winner[2] if winner and winner[0] < width else None))
