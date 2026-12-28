"""Direct bilinear derivatives and a basis adapted to a singular first Hessian."""

from fractions import Fraction as Q
from math import gcd, lcm

from .casimir_bounds import MAX_DEGREE, direction, scale_range, unpack
from .casimir_masses import clock, combine, joint, scaled
from .casimir_profiles import ZERO, bilinear, powers
from .casimir_shells import check, relative

FIELD = ((1, 1), (-1, 1))
GAP = (2, 0, 0, 2)  # (∂U+∂V)²−(∂V−∂U)² = 4∂U∂V
NULL = {"order": 40, "curvature": ["0", "0"]}


def adapted(blocks):
    """An integer direction spanning the leading rank-one image, if visible.

    This is a heuristic for choosing a change of basis. All three entries
    are recomputed from the full spectral sum, even if the heuristic fails.
    """
    rows = sorted(
        (k * block.weight, a, b, c)
        for block in blocks
        for k, (_, a, b, c) in enumerate(powers(block, MAX_DEGREE), 1)
        if a or b or c
    )
    if not rows:
        return FIELD
    d, a, b, c = rows[0]
    if (len(rows) > 1 and rows[1][0] == d) or a * c != b * b:
        return FIELD
    x, y = (a, b) if a else (b, c)
    m = lcm(x.denominator, y.denominator)
    u, v = int(m * x), int(m * y)
    j = gcd(u, v)
    if u < 0 or (u == 0 and v < 0):
        j = -j
    u, v = u // j, v // j
    if abs(u) == abs(v):
        return FIELD
    return (u, v), (-v, u)


def zero_test(blocks, vector):
    """Newton identities: the first p power sums determine all higher ones.

    First derivatives vanish by inversion. If this bilinear derivative also
    vanishes in degrees 1..p for each block, it stays zero in the product
    of heat kernels and therefore in the full integrated answer.
    """
    for block in blocks:
        p = block.group.order
        if p * block.weight > MAX_DEGREE:
            return False
        if any(bilinear(vector, a, b, c) for _, a, b, c in powers(block, MAX_DEGREE)[:p]):
            return False
    return True


def spectral(blocks, x, cut, depth, vector):
    if zero_test(blocks, vector):
        return NULL | {"direction": list(vector), "newton": [b.group.order for b in blocks]}
    return direction(blocks, x, cut, depth, vector)


def project(vac, vector, lam):
    """Directional second derivative from the unnormalised field basis."""
    if vac is None:
        return NULL.copy()
    u, v = vector[:2]
    r, t = vector[-2:]
    a, b, c, d = u + v, v - u, r + t, t - r
    weights = (Q(a * c, 4), Q(a * d + b * c, 4), Q(b * d, 4))
    rows = [(e, w) for e, w in zip(vac, weights, strict=True) if w]
    k = min(e["order"] for e, _ in rows)
    val = sum((scaled(e, k, lam).scale(w) for e, w in rows), ZERO)
    return {"order": k, "curvature": relative(val).record()}


def vectors(frame):
    u, v = frame
    return u, u + v, v


def summary(row, verbose):
    if verbose or "newton" in row:
        return row
    return {k: row[k] for k in ("direction", "order", "last", "curvature")}


def evaluate(blocks, x, cut, depth, vac, sign, demand, verbose):
    lam = scale_range(x)
    basis = adapted(blocks)
    axes = vectors(basis)
    field = vectors(FIELD)
    needed = list(dict.fromkeys([*axes, *field]))
    raw = {v: spectral(blocks, x, cut, depth, v) for v in needed}
    background = {v: project(vac, v, lam) for v in needed}
    primary = joint([background[v] for v in axes], [raw[v] for v in axes], sign, lam)
    f = [combine(background[v], raw[v], sign, lam) for v in field]
    (a, b), (c, d) = basis
    check(a * d != b * c)
    det = unpack(primary["determinant"]).scale(Q(4, (a * d - b * c) ** 2))
    total = primary | {"entries": f, "determinant": relative(det).record()}
    test = clock(total, lam, demand)
    if test["test"] == "open" and total["status"] == "minimum":
        raw[GAP] = spectral(blocks, x, cut, depth, GAP)
        diff = combine(project(vac, GAP, lam), raw[GAP], sign, lam)
        test = clock(total, lam, demand, diff) | {"difference": diff}
    verdict = test["test"]
    if verdict == "unstable":
        verdict = total["status"]
    data = {
        "basis": [list(v) for v in basis],
        "loop": [summary(e, verbose) for e in raw.values()],
        "total": total,
        "clock": test,
        "verdict": verdict,
    }
    if basis != FIELD:
        data["adapted"] = primary
    return data
