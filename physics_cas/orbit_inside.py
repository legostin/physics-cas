"""Construct actual actions and certify whole line segments of their scaled parameters."""

from fractions import Fraction as Q

from .coherence_fit import interior, span, union
from .contrast import dot
from .latent_lp import add_eq, vector
from .latent_models import axis
from .orbit_cuts import combine
from .orbit_design import realize
from .orbit_models import check
from .orbit_resolution import complete


def accepts(strips, point):
    if point[-1] <= 0:
        return False
    for item in strips:
        f, g = item.factors(point)
        if not item.lo * point[-1] <= f * g <= item.hi * point[-1]:
            return False
    return True


def controls(strips, left, right):
    """Bernstein coefficients for both sides of each scaled measurement inequality."""
    x, y = left[-1], right[-1]
    for item in strips:
        a, b = item.factors(left)
        c, d = item.factors(right)
        for sign, value in ((1, item.lo), (-1, item.hi)):
            yield (
                sign * (a * b - x * value),
                sign * (a * d + b * c - (x + y) * value) / 2,
                sign * (c * d - y * value),
            )


def approach(strips, start, end):
    """Largest dyadic prefix passing the sufficient quadratic positivity test."""
    parts = list(controls(strips, start, end))

    def inside(u):
        if start[-1] * (1 - u) + end[-1] * u <= 0:
            return False
        s = 1 - u
        return all(
            s * a + u * b >= 0 and s * s * a + 2 * s * u * b + u * u * c >= 0 for a, b, c in parts
        )

    if inside(Q(1)):
        return end
    lo, hi = Q(0), Q(1)
    for _ in range(28):
        mid = (lo + hi) / 2
        if inside(mid):
            lo = mid
        else:
            hi = mid
    return combine(1 - lo, start, lo, end)


def central(strips, rows, n):
    """Try local midpoints and matched remote readings. Only a witness heuristic."""
    square = axis(n, n - 1)
    local = {r.f: (r.lo + r.hi) / 2 for r in strips if r.gain == square}
    if not local:
        return None
    cuts = rows.copy()
    for f, y in local.items():
        add_eq(cuts, f, y)
    for r in strips:
        if r.gain != square and r.f in local:
            add_eq(cuts, combine(local[r.f], r.gain, -(r.lo + r.hi) / 2, square), Q(0))
    sol, ok = interior(cuts, {"D": square}, None)
    return vector(sol, "point")[:-1] if ok else None


def fill(p, rec, state, goals, proof, extra=()):
    strips, rows, point = state
    ref = rec["reference"]
    witnesses = []
    points = []
    positions = {}

    def record(w):
        if w in positions:
            return positions[w]
        check(accepts(strips, w) and all(dot(a, w) <= b for a, b in rows))
        gains = complete(p, ref, w)
        model = realize(p, ref, w[:-1], w[-1], gains)
        if proof:
            proof.model(p, w[:-1], model, gains)
            proof.readings(strips, w)
        positions[w] = len(points)
        points.append(w)
        witnesses.append(model)
        return positions[w]

    # Vertices of an outer approximation need not be physical. Try interior
    # combinations too. Never infer existence from an LP point alone.
    mid = central(strips, rows, len(point))
    candidates = [mid, point] if mid else [point]
    for item in rec["bounds"].values():
        a, b = [vector(e, "point") for e in item["bounds"]]
        candidates.extend([combine(Q(1, 2), a, Q(1, 2), b), a, b])
    candidates.extend(extra)
    for w in dict.fromkeys(candidates):
        if accepts(strips, w):
            record(w)
    rec["models"] = witnesses
    if not points:
        return
    for w in extra:
        if w not in positions:
            record(approach(strips, points[0], w))
    segments = []
    for key, form in goals.items():
        for sign, item in zip((-1, 1), rec["bounds"][key]["bounds"], strict=True):
            w = vector(item, "point")
            if "ray" in item:
                w = combine(1, w, 1, vector(item, "ray"))
            start = max(points, key=lambda v: sign * dot(v, form))
            if sign * dot(start, form) >= sign * dot(w, form):
                continue
            record(approach(strips, start, w))
    # A verified segment fills each target between its endpoints, even
    # though a line in (X,D) need not be a line in the original action.
    for j in range(1, len(points)):
        for i in range(j):
            parts = list(controls(strips, points[i], points[j]))
            if all(min(t) >= 0 for t in parts):
                if proof:
                    proof.segment(parts)
                segments.append([i, j])
                break
    rec["segments"] = segments
    rec["inner"] = {}
    for k, form in goals.items():
        values = [dot(form, w) for w in points]
        pieces = [span([x, x], [True, True]) for x in values]
        pieces.extend(span(sorted([values[i], values[j]]), [True, True]) for i, j in segments)
        rec["inner"][k] = union(pieces)
