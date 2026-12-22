"""Recognize exact attainment on two support endpoints and three active bands."""

import sympy as sp

from .layered import decay
from .validated import ONE, Unresolved
from .yukawa import point, render


def _solve(a, b, c, d, x, y):
    """Cramer's rule with outward intervals enclosing the exact expressions."""
    det = a * d + -(b * c)
    inv = det.inverse()
    return (x * d + -(b * y)) * inv, (a * y + -(x * c)) * inv, det


def _candidate(p, i, j):
    # The active sides are Y(b) = x, Y(c) = y, Y(d) = z.
    b, c, d = p.times[i], p.times[j], p.times[-1]
    x = p.rows[i][1] + p.rows[i][2]
    y = p.rows[j][1] - p.rows[j][2]
    z = p.rows[-1][1] - p.rows[-1][2]
    P, Q = point(x - y), point(x - z)

    def column(m):
        first = decay(m * b)
        return first + -decay(m * c), first + -decay(m * d), ONE + -decay(m * d)

    r, s = p.support
    ar, er, hr = column(r)
    ax, ex, hx = column(s)
    am, em, _ = column(p.mass)
    B, C, det = _solve(ar, er, ax, ex, hr, hx)
    if min(B.lo, C.lo) <= 0:
        return None
    gain = B * am + C * em
    if gain.lo <= 0:
        return None
    v = (point(p.target) + -(B * P) + -(C * Q)) * gain.inverse()
    u, w, _ = _solve(ar, ax, er, ex, P + v * am, Q + v * em)
    if min(v.lo, u.lo, w.lo) <= 0:
        return None
    offset = point(x) + v * decay(p.mass * b) + -(u * decay(r * b)) + -(w * decay(s * b))
    margins = []
    for k, (t, (_, center, error)) in enumerate(zip(p.times, p.rows, strict=True)):
        if k in (i, j, len(p.times) - 1):
            # These equalities hold by construction, not by interval overlap.
            continue
        obs = offset + u * decay(r * t) + w * decay(s * t) + -(v * decay(p.mass * t))
        lo, hi = obs.rational()
        margins.extend([lo - (center - error), (center + error) - hi])
    if min(margins) < 0:
        return None
    return {
        "active": [i, j, len(p.times) - 1],
        "sides": ["upper", "lower", "lower"],
        "determinant": render(det),
        "multipliers": [render(B), render(C)],
        "gain": render(gain),
        "minimum": render(v),
        "offset": render(offset),
        "weights": [render(u), render(w)],
        "inactive_slack": str(min(margins)),
    }


def recognize(p, results, threshold):
    if p.profiles or not p.support or threshold["source"] is None:
        return None
    case = next(item for item in results if item["cap"] == threshold["source"])
    weights = case["certificate"]["weights"]
    # Use signs only to suggest an active set. No downstream proof relies
    # on the optimality (or even accuracy) of this numerical suggestion.
    for i in range(1, len(weights) - 2):
        if sp.Rational(weights[i][0]) <= 0:
            continue
        for j in range(i + 1, len(weights) - 1):
            if sp.Rational(weights[j][1]) >= 0:
                continue
            try:
                found = _candidate(p, i, j)
            except Unresolved:
                continue
            if found is not None:
                return found
    return None
