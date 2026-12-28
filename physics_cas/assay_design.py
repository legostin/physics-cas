"""Design a pair of mixtures and prove its bound with an adversarial ensemble."""

from fractions import Fraction as Q
from itertools import combinations, product

from .assay_data import DESIGNS, SIDES, check, contrast, limits, sparse
from .contrast import dot
from .dual_scale import minimize


def design(model, kind):
    """Solve a homogeneous game. Use raw coefficients to keep denominators small."""
    check(kind in DESIGNS)
    indices = range(len(model.names))
    pairs = list(combinations(indices, 2))
    corners = model.corners
    rows = []
    for i, j in pairs:
        v = tuple(c.direction * (c.values[j] - c.values[i]) for c in corners)
        rows.extend(((), tuple(s * x for x in v), 1, 0) for s in (1, -1))
    # A single common target, or independent nonnegative left/right margins.
    unit = tuple(Q(1) if kind == "raw" else c.base for c in corners)
    if kind == "gap":
        for k in SIDES:
            u = tuple(c.base if c.side == k else 0 for c in corners)
            rows.append(((), u, 1, 1))
    else:
        rows.append(((), unit, 1, 1))
    fit = minimize(rows, 0)
    check(0 <= fit.scale < 1)
    scale = 1 / (1 - fit.scale)
    value = scale - 1
    # Convert the prices of oriented edges to net mass fractions.
    w = [Q(0)] * len(indices)
    for n, (i, j) in enumerate(pairs):
        a = scale * (fit.prices.get(2 * n, 0) - fit.prices.get(2 * n + 1, 0))
        w[i] += a
        w[j] -= a
    check(sum(w) == 0 and sum(map(abs, w)) == (2 if value else 0))
    margins = [scale * fit.prices.get(i, 0) for i in range(2 * len(pairs), len(rows))]
    check(min(margins) >= 0 and sum(margins) == value)
    if len(margins) == 1:
        margins *= 2
    targets = dict(zip(SIDES, margins, strict=True))
    for c, u in zip(corners, unit, strict=True):
        check(c.direction * dot(w, c.values) >= targets[c.side] * u)

    prices = tuple(t * scale for t in fit.weights)
    # The ensemble proves that no other mass vectors can improve the margins.
    spread = tuple(
        sum(p * c.direction * c.values[i] for p, c in zip(prices, corners, strict=True) if p)
        for i in indices
    )
    check(min(prices) >= 0 and max(spread) - min(spread) == value)
    if kind == "gap":
        for k in SIDES:
            check(sum(p * c.base for p, c in zip(prices, corners, strict=True) if c.side == k) >= 1)
    else:
        check(dot(prices, unit) == 1)
    result = {
        "value": str(value),
        "margins": {k: str(v) for k, v in targets.items()},
        "weights": sparse(model.names, w),
        "prices": sparse(map(str, range(len(prices))), prices),
        "spread": list(map(str, spread)),
    }
    if value:
        result["pair"] = material_pair(model, w)
        result["ratios"] = {k: list(map(str, b)) for k, b in limits(model, w).items()}
    if kind == "raw":
        result["bias"] = bias(model, prices, spread, value)
    elif kind == "gap":
        result["noise"] = str(min(Q(1), value / 2))
    else:
        result["noise"] = str(min(Q(1), value))
    return result


def material_pair(model, w):
    return {
        k: sparse(model.names, (max(sign * a, Q(0)) for a in w))
        for sign, k in ((1, "A"), (-1, "B"))
    }


def bias(model, prices, spread, value):
    """A common offset and a relative scale hide the entire basis."""
    mid = (max(spread) + min(spread)) / 2
    radius = value / 2
    stable = min(c.base for c in model.corners) > radius * sum(map(abs, model.ref))
    result = {"radius": str(radius), "stable": stable}
    if not stable:
        return result
    scaled = []
    for k, s in zip(SIDES, (-1, 1), strict=True):
        rows = [(p, c) for p, c in zip(prices, model.corners, strict=True) if c.side == k and p]
        mass = sum(p for p, _ in rows)
        check(mass > 0)
        point = tuple(
            sum(p * c.point[j] for p, c in rows) / mass for j in range(len(model.parameters))
        )
        delta = tuple(s * (mid - t) for t in spread)
        check(max(map(abs, delta)) == radius)
        corrected = tuple(x + e for x, e in zip(model.evaluate(point), delta, strict=True))
        check(dot(model.ref, corrected) > 0)
        scaled.append(tuple(mass * a for a in corrected))
        result[k] = {
            "point": list(map(str, point)),
            "amplitude": str(mass),
            "offsets": list(map(str, delta)),
        }
    check(all(v - u == mid for u, v in zip(*scaled, strict=True)))
    return result | {"shift": str(mid)}


def neighbors(v, n):
    a = tuple(int(n * t) for t in v)
    rem = [i for i, t in enumerate(v) if a[i] != t * n]
    for indices in combinations(rem, n - sum(a)):
        yield tuple(Q(t + (i in indices), n) for i, t in enumerate(a))


def round_pair(model, r, n):
    """Enumerate neighboring grid cells on the two mass simplices."""
    weights = [Q(r["weights"].get(k, 0)) for k in model.names]
    sides = [tuple(max(s * t, Q(0)) for t in weights) for s in (1, -1)]
    best = None
    count = 0
    for a, b in product(*(neighbors(v, n) for v in sides)):
        count += 1
        w = tuple(t - u for t, u in zip(a, b, strict=True))
        margin = min(c.direction * x for x, c in zip(model.ratios(w), model.corners, strict=True))
        if best is None or margin > best[0]:
            best = (margin, w)
    margin, w = best
    # Moving fractions up to tau on each body changes its response by
    # at most tau times the difference between extreme basis responses.
    tau = min(
        c.direction * dot(w, c.values) / (2 * (max(c.values) - min(c.values)))
        for c in model.corners
    )
    return {
        "parts": n,
        "count": count,
        "margin": str(margin),
        "mass_tolerance": str(max(Q(0), tau)),
        "pair": material_pair(model, w),
        "ratios": {k: list(map(str, b)) for k, b in limits(model, w).items()},
    }


def triples(model, reference):
    """Best two additional catalog probes under equal absolute errors."""
    k0 = tuple(reference)
    corners = model.corners
    keys = [p for p in combinations(sorted(model.catalog), 2) if set(p) != set(k0)]
    rows = {}
    for key in [k0, *keys]:
        w = contrast(model.catalog, key)
        col = tuple(-c.direction * dot(w, c.values) for c in corners)
        rows[key] = [((), tuple(s * t for t in col), 1, 0) for s in (1, -1)]
    rhs = [((), tuple(c.base if c.side == k else 0 for c in corners), 1, 1) for k in SIDES]
    first = None
    count = separated = winners = 0
    for i, j in combinations(keys, 2):
        r = minimize([*rows[k0], *rows[i], *rows[j], *rhs], 0)
        check(0 <= r.scale < 1)
        d = r.scale / (1 - r.scale)
        count += 1
        separated += int(d > 0)
        if first is None or d > first[0]:
            winners = 1
            first = d, (k0, i, j), r
        elif d == first[0]:
            winners += 1
    check(first is not None)
    d, chosen, r = first
    x = [p * (d + 1) for p in r.weights]
    a = [r.prices.get(i, 0) * (d + 1) for i in range(8)]
    w = [a[2 * i] - a[2 * i + 1] for i in range(3)]
    check(sum(map(abs, w)) == (1 if d else 0))
    values = [[dot(contrast(model.catalog, key), c.values) for key in chosen] for c in corners]
    check(
        all(
            c.direction * dot(w, v) >= a[6 + (c.side == "right")] * c.base
            for v, c in zip(values, corners, strict=True)
        )
    )
    match = [
        [
            sum(t * v[i] for v, c, t in zip(values, corners, x, strict=True) if c.side == k and t)
            for i in range(3)
        ]
        for k in SIDES
    ]
    check(a[6] + a[7] == d and min(v[0] for v in match) >= 1)
    check(max(abs(u - v) for u, v in zip(*match, strict=True)) == d)
    return {
        "count": count,
        "separated": separated,
        "optimal": winners,
        "pairs": [list(k) for k in chosen],
        "weights": list(map(str, w)),
        "margins": list(map(str, a[6:])),
        "prices": sparse(map(str, range(len(x))), x),
        "match": [list(map(str, p)) for p in match],
        "distance": str(d),
        "noise": str(min(Q(1), d / 2)),
    }
