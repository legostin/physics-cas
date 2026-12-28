"""Classify spectator couplings using integer correlations and continuous matching errors."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

from .anchor_geometry import charges, compile_model
from .binary_forms import compile_forms, corners
from .contrast import dot
from .reciprocity_modes import assignments
from .spectral_relations import check


def farey(lo, hi):
    """Smallest denominator of any fraction in a closed subinterval of [0,1].

    Strict bounding neighbours have determinant one. Every fraction inside
    has denominator at least the sum, including at the two target endpoints.
    """
    check(0 <= lo <= hi <= 1)
    if not lo or hi == 1:
        return (0 if not lo else 1), 1, None
    a, b, c, d = 0, 1, 1, 1
    while True:
        m = Q(a + c, b + d)
        if lo <= m <= hi:
            check(b * c - a * d == 1 and Q(a, b) < lo and hi < Q(c, d))
            return a + c, b + d, [a, b, c, d]
        if m < lo:
            x, y = lo.as_integer_ratio()
            k = (b * x - a * y - 1) // (c * y - d * x)
            check(k > 0)
            a, b = a + k * c, b + k * d
        else:
            x, y = hi.as_integer_ratio()
            k = (c * y - d * x - 1) // (b * x - a * y)
            check(k > 0)
            c, d = c + k * a, d + k * b


def first(lo, hi):
    """Minimize max(|i|,|j|) for i + rho*j=0 and (i,j) nonzero."""
    check(lo <= hi)
    if lo <= 0 <= hi:
        return {"count": 1, "correlations": [0, 1], "ratio": "0"}
    sign = 1 if lo > 0 else -1
    a, b = sorted([abs(lo), abs(hi)])
    invert = a > 1
    left, right = (1 / b, 1 / a) if invert else (a, min(Q(1), b))
    u, v, near = farey(left, right)
    i, j = (v, u) if invert else (u, v)
    target = sign * Q(i, j)
    check(lo <= target <= hi)
    return {
        "count": v,
        "correlations": [-sign * i, j],
        "ratio": str(target),
        "reciprocal": invert,
        "fraction_interval": [str(left), str(right)],
        "neighbours": near,
    }


def construction(pairs, correlations):
    """A compact realization with one shared sector and at most two distinct leaves."""
    (shared,) = set(pairs[0]) & set(pairs[1])
    leaves = [j if i == shared else i for i, j in pairs]
    axes = []
    last = 0
    for end in sorted(set(map(abs, correlations))):
        if end == last:
            continue
        axis = [0, 0, 0]
        axis[shared] = 1
        for k, u in zip(leaves, correlations, strict=True):
            if end <= abs(u):
                axis[k] = 1 if u > 0 else -1
        axes.append([end - last, axis])
        last = end
    check([sum(k * p[i] * p[j] for k, p in axes) for i, j in pairs] == correlations)
    return axes


def balanced(n):
    # Each labelled spectator has 4^3 choices. Its zero orientation can occur twice.
    # Given j active wraps of the common sector, each leaf must sum to zero there.
    return 2**n * sum(comb(n, j) * 16 ** (n - j) * comb(2 * j, j) ** 2 for j in range(n + 1))


def controls(problem, pair, signs, edges):
    """The coefficients of half the force diagonal difference in Bernstein form."""
    _, _, dormant = charges(problem, pair, signs)
    n = len(problem.parameters)

    def edge(i, j):
        p = tuple(int(k in (i, j)) for k in range(3))
        forms = compile_forms(n, [(1, *dormant(p))])
        return {k: Q(z.a - z.c, 2 * z.h) for k, z in forms.items()}

    x, y = (edge(*ij) for ij in edges)
    ends = [2 * i for i in corners(n)]
    return [(x[i], y[i]) for i in sorted(x)], [(x[i], y[i]) for i in ends]


def bounds(points):
    x = [a for a, _ in points]
    if min(x) <= 0 <= max(x):
        return None
    ratios = [b / a for a, b in points]
    return min(map(abs, x)), min(ratios), max(ratios)


def source(data, edges):
    co, ends = data
    s = bounds(co)
    if not s:
        return {"status": "unresolved"}
    x, lo, hi = s
    z = first(lo, hi)
    candidates = [b / a for a, b in ends]
    target = Q(z["ratio"])
    below = min(range(len(ends)), key=lambda i: candidates[i])
    above = max(range(len(ends)), key=lambda i: candidates[i])
    hit = candidates[below] <= target <= candidates[above]
    if hit:
        z["corner_ids"] = [below, above]
        z["axes"] = construction(edges, z["correlations"])
    return {
        "ratio": [str(lo), str(hi)],
        "coefficient_floor": str(x),
        "status": "attained" if hit else "lower_bound",
        "first": z,
    }


def separate(sources):
    """A uniform positive bound over the entire nonzero integer lattice."""
    if len(sources) < 2:
        return
    z = [bounds(co) for co, _ in sources.values()]
    if not all(z):
        return
    (a, l, h), (b, u, v) = z
    gap = max(l - v, u - h)
    if gap <= 0:
        return
    # If j != 0, |(rho_1 - rho_2) j| >= gap. If j=0 then |i|>=1.
    nonzero = gap / (1 / a + 1 / b)
    zero = max(a, b)
    lower = min(nonzero, zero)
    trials = [
        max(abs(x) for x, _ in row) for row in zip(*(t[1] for t in sources.values()), strict=True)
    ]
    check(min(trials) >= lower)
    return {
        "gap": str(gap),
        "second_nonzero": str(nonzero),
        "second_zero": str(zero),
        "lower": str(lower),
        "upper": str(min(trials)),
        "corner_id": trials.index(min(trials)),
        "sharp": min(trials) == lower,
    }


def catalogue(geometry, pair, n):
    check(isinstance(geometry, dict) and isinstance(pair, str) and type(n) is int and 0 <= n <= 128)
    sources = geometry.get("source")
    keys = [sources] if isinstance(sources, str) else sources
    check(isinstance(keys, list) and 1 <= len(keys) <= 2 and all(isinstance(k, str) for k in keys))
    check(
        len(keys) == len(set(keys))
        and isinstance(geometry.get("sectors"), list)
        and len(geometry["sectors"]) == 3
    )
    # JSON round-trips sort dictionaries. Keep all source-dependent certificates ordered.
    models = {k: compile_model(geometry | {"source": k}, pair) for k in sorted(keys)}
    p = next(iter(models.values()))
    _, _, profiles = assignments(p.sectors, geometry.get("rules", [-1, 0, 1]))
    records = {}
    for signs in sorted(profiles):
        optical = [dot(c[-1][1:], signs) for c in p.corners]
        check(min(optical) > 0 or max(optical) < 0, "Возможен нулевой отклик опорного прибора")
        name = "mix" + "".join("P" if j > 0 else "N" for j in signs)
        edges = [(i, j) for i, j in combinations(range(3), 2) if signs[i] != signs[j]]
        z = {"edges": [list(k) for k in edges], "balanced": balanced(n) if edges else 64**n}
        if edges:
            by_source = {k: controls(p, pair, signs, edges) for k, p in models.items()}
            z["sources"] = {k: source(t, edges) for k, t in by_source.items()}
            z["joint"] = separate(by_source)
        records[name] = z
    return {
        "sectors": list(p.sectors),
        "pair": pair,
        "slots": n,
        "assignments": 64**n,
        "parameters": list(p.parameters),
        "profiles": records,
    }
