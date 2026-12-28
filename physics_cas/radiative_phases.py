"""Finite exclusion of non-inversion stationary offsets of two independent waves."""

from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache

from .casimir_bounds import majorant, radii, scale_range
from .casimir_profiles import ZERO
from .casimir_shells import check, lower, spectrum, upper
from .radiative_series import coefficients
from .shield_fourier import Group


def phase_model(blocks):
    # The active phases are pinned. Differentiate only the origins of
    # the extra waves, with respect to which the field Jacobian is invertible.
    out = []
    for i, b in enumerate(blocks):
        rows = tuple((h if i else 0, k if i else 0, h, k, c) for _, _, h, k, c in b.terms)
        out.append(replace(b, terms=rows, shift=(Q(0), Q(0))))
    return tuple(out)


def dual(blocks):
    if len(blocks) == 2:
        return blocks[1].group
    return Group(blocks[1].group.order, blocks[2].group.order, 0)


def length(u):
    return abs(u[0]) + abs(u[1])


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def basis(g, maximum):
    # Reduced lattice basis. A short second vector minimises off-axis terms.
    points = sorted(
        (
            (i, j)
            for i in range(maximum + 1)
            for j in range(-maximum, maximum + 1)
            if (i or j > 0) and i + abs(j) <= maximum and g.survives((i, j))
        ),
        key=lambda u: (length(u), max(map(abs, u)), u),
    )
    if not points:
        return None
    p = points[0]
    q = next((v for v in points if det(p, v)), None)
    if q is None or abs(det(p, q)) != g.order:
        return None
    return p, q


def reduce_rows(co, p, q):
    u = det(p, q)
    for (d, i, j), c in sorted(co.items()):
        m, n = det((i, j), q), det(p, (i, j))
        check(m % u == n % u == 0)
        m, n = m // u, n // u
        if n < 0 or (n == 0 and m < 0):
            m, n = -m, -n
        yield d, m, n, c


def classify(blocks, x, cut, depth):
    return _classify(phase_model(blocks), x, cut, depth)


@lru_cache(maxsize=256)
def _classify(blocks, x, cut, depth):
    g = dual(blocks)
    frame = basis(g, 7)
    if frame is None:
        return {"complete": False}
    p, q = frame
    first, second = length(p), length(q)
    stop = min(11, second + depth)
    n = sum(t.group.order for t in blocks)
    scale = scale_range(x).hi
    co = coefficients(blocks, x, stop, cut)
    finite = [[Q(0), Q(0)], [Q(0), Q(0)]]
    lead = ZERO
    plus = minus = ZERO
    sides = Q(0)
    heads = []
    for d, m, l, c in reduce_rows(co, p, q):
        # Bound both components by |sin(alpha)| and |sin(beta)|.
        # For the transverse row, collect the near-resonant modes
        # before estimating their absolute values.
        if m:
            check(d >= first)
            if d == first and (m, l) == (1, 0):
                lead += c
                heads.append([d, m, l, c.record()])
            else:
                u = abs(m) * c.absolute().hi * scale ** (d - first)
                finite[0][0] += u * abs(m)
                finite[0][1] += u * l
        if l:
            check(d >= second)
            if d == second and l == 1 and abs(m) <= 1:
                plus += c
                minus += c.scale((-1) ** abs(m))
                sides += 2 * abs(m) * c.absolute().hi
                heads.append([d, m, l, c.record()])
            else:
                u = l * c.absolute().hi * scale ** (d - second)
                finite[1][0] += u * abs(m)
                finite[1][1] += u * l
    rows = radii(blocks, n, scale)
    base, tail = spectrum(n, cut)
    speeds = [Q(max(map(abs, v)), g.order) for v in (q, p)]
    inner = majorant(rows, Q(1), stop + 1)
    errors = []
    bounds = []
    for i, k in enumerate((first, second)):
        outer = majorant(rows, Q(1), k)
        far = upper(tail * Q(outer["bound"]))
        close = upper(base.hi * Q(inner["bound"]) * scale ** (stop + 1 - k))
        bounds.append([str(far), str(close)])
        errors.append(
            [
                upper(
                    t + (far + close) * speeds[i] * speeds[j] + (sides if (i, j) == (1, 0) else 0)
                )
                for j, t in enumerate(finite[i])
            ]
        )
    strength = [lower(lead.absolute().lo), lower(min(plus.absolute().lo, minus.absolute().lo))]
    (a, b), (c, d) = errors
    u, v = strength[0] - a, strength[1] - d
    return {
        "basis": [list(p), list(q)],
        "last": stop,
        "index": g.order,
        "heads": heads,
        "signs": [plus.record(), minus.record()],
        "strength": list(map(str, strength)),
        "speeds": list(map(str, speeds)),
        "bounds": bounds,
        "errors": [list(map(str, t)) for t in errors],
        "complete": u > 0 and v > 0 and u * v > b * c,
    }
