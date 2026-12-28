"""Synthesize isometric pairs of extra waves for a prescribed finite translation group."""

from fractions import Fraction as Q
from itertools import product
from math import gcd

from .casimir_profiles import Block, active
from .casimir_shells import check
from .shield_fourier import Group, schemes
from .torus_metric import LOW


def frames(bound):
    # One primitive direction in the first quadrant fixes an unordered pair
    # of orthogonal lines. Reversals are absorbed into the phase groups.
    for a in range(1, bound + 1):
        for b in range(bound + 1):
            if gcd(a, b) == 1:
                width = bound // max(a, b)
                for r, t in product(range(1, width + 1), repeat=2):
                    yield a, b, r, t


def waves(frame):
    a, b, r, t = frame
    return (a * r, b * r), (-b * t, a * t)


def designs(g, cap, bound):
    """All distinct phase pairs in a single group, or two separate regular polygons."""
    shared = [
        h for p in range(5, cap + 1) for h in schemes(p) if not any(h.survives(k) for k in LOW)
    ]
    for frame in frames(bound):
        (x, y), (u, v) = waves(frame)
        for h in shared:
            # z belongs to H iff h.a*z1 and h.b*z2-h.k*z1 are integers.
            if g.survives((h.a * x, h.a * y)) and g.survives(
                (h.b * u - h.k * x, h.b * v - h.k * y)
            ):
                yield frame, h
        for p in range(3, cap - 2):
            if not g.survives((p * x, p * y)):
                continue
            for q in range(3, cap - p + 1):
                if g.survives((q * u, q * v)):
                    yield frame, (p, q)


def phases(orbit):
    if isinstance(orbit, tuple):
        p, q = orbit
        return [Group(p, 1, 0), Group(1, q, 0)]
    return [orbit]


def offset(orbit, signs):
    """Represent the four inversion-invariant cosets by their two dual signs."""
    g = Group(*orbit, 0) if isinstance(orbit, tuple) else orbit
    i, j = ((1 - s) // 2 for s in signs)
    return Q(i, 2 * g.a), Q(j * g.a + i * g.k, 2 * g.order)


def orientations(orbit):
    """Record which of the four older sign flips reach the new classes."""
    g = Group(*orbit, 0) if isinstance(orbit, tuple) else orbit
    nodes = set(g.nodes())
    for signs in product((1, -1), repeat=2):
        x, y = offset(orbit, signs)
        ops = [
            (s, t)
            for s, t in product((1, -1), repeat=2)
            if ((Q(1 - s, 4) - x) % 1, (Q(1 - t, 4) - y) % 1) in nodes
        ]
        yield signs, ops


def blocks(g, frame, orbit, signs):
    a, b, r, t = frame
    sq = a * a + b * b

    def block(h, terms, shift):
        return Block(h, 1, Q(2, h.order * sq), Q(g.order, 4 * h.order * sq), terms, shift)

    u, v = waves(frame)
    x = (*u, 1, 0, Q(1, r))
    y = (*v, 0, 1, Q(1, t))
    i, j = offset(orbit, signs)
    groups = phases(orbit)
    if len(groups) == 2:
        return active(g), block(groups[0], (x,), (i, Q(0))), block(groups[1], (y,), (Q(0), j))
    return active(g), block(groups[0], (x, y), (i, j))


def translations(g, frame, orbit):
    """Return explicit permutations by recording the translated zero of each orbit."""
    u, v = waves(frame)
    groups = phases(orbit)
    steps = []
    for h in groups:
        pos = {t: i for i, t in enumerate(h.nodes())}
        col = []
        for x, y in g.nodes():
            m = (u[0] * x + u[1] * y) % 1
            n = (v[0] * x + v[1] * y) % 1
            key = (m if h.a > 1 else Q(0), n if h.b > 1 or h.k else Q(0))
            check(key in pos, "Сдвиг сектора нарушает перестановку радиусов")
            col.append(pos[key])
        steps.append(col)
    return steps


def candidates(g, cap, bound, pick):
    for frame, orbit in designs(g, cap, bound):
        suffix = list(orbit) if isinstance(orbit, tuple) else orbit.record()
        for signs, equivalent in orientations(orbit):
            identifier = [*frame, *suffix, *signs]
            if pick is not None and pick != identifier:
                continue
            yield (
                {
                    "id": identifier,
                    "waves": [list(t) for t in waves(frame)],
                    "orbit": suffix,
                    "shifts": translations(g, frame, orbit),
                    "sign_flips": [list(z) for z in equivalent],
                },
                blocks(g, frame, orbit, signs),
            )
