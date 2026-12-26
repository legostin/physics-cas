"""Simultaneous ratio bounds over continuous boxes of independent physical inputs."""

from fractions import Fraction as Q
from itertools import product
from math import lcm

from .contrast import dot
from .mirror_models import check


def faces(dim):
    # Products of multilinear Bernstein basis functions have a common
    # multiplicity for all ordered pairs of corners of the same face.
    rows = {}
    for i, j in product(range(2**dim), repeat=2):
        rows.setdefault((i & j, i | j), []).append((i, j))
    return tuple(tuple(c) for c in rows.values())


def factor(rows):
    denom = lcm(*(x.denominator for row in rows for x in row))
    return denom, tuple(tuple(int(x * denom) for x in row) for row in rows)


def at(row, v):
    return tuple(sum(a * b for a, b in zip(r, v, strict=True)) for r in row)


def position(p, idx):
    return {
        k: bounds[(idx >> (len(p.parameters) - 1 - j)) & 1]
        for j, (k, bounds) in enumerate(p.parameters.items())
    }


def point(p, x):
    return {k: str(v) for k, v in x.items() if k in p.parameters}


def crossing(p, b, d, e):
    for arr in (b, d):
        for i, u in enumerate(arr):
            if not u and e[i]:
                return position(p, i)
            for shift in range(len(p.parameters)):
                j = i ^ (1 << shift)
                v = arr[j]
                if u * v < 0 and u * e[j] != v * e[i]:
                    lo, hi = position(p, i), position(p, j)
                    return {k: (u * hi[k] - v * lo[k]) / (u - v) for k in lo}
    return None


class Bounds:
    def __init__(self, p):
        self.p = p
        self.faces = faces(len(p.parameters))
        self.source = factor([c[p.source] for c in p.corners])
        self.clock = factor([c[-1] for c in p.corners])
        self.pairs = {
            key: factor([tuple(a - b for a, b in zip(c[i], c[j], strict=True)) for c in p.corners])
            for key, (i, j) in p.pairs.items()
        }

    def load(self, axis):
        self.axis = axis
        self.b = at(self.source[1], axis[1:])
        self.e = at(self.clock[1], axis[1:])
        self.sums = tuple(abs(sum(self.e[i] for i, _ in face)) for face in self.faces)

    def bound(self, key):
        b, e = self.b, self.e
        denom, rows = self.pairs[key]
        d = at(rows, self.axis[1:])
        if min(b) < 0 < max(b) or min(d) < 0 < max(d):
            return Q(0), crossing(self.p, b, d, e)
        # Both factors have fixed signs. It suffices to compare their
        # product against both signs of the optical derivative.
        best = None
        corner = None
        for face, bot in zip(self.faces, self.sums, strict=True):
            if not bot:
                continue
            top = abs(sum(b[i] * d[j] for i, j in face))
            if (
                best is None
                or top * best[1] < best[0] * bot
                or (len(face) == 1 and corner is None and top * best[1] == best[0] * bot)
            ):
                best = top, bot
                corner = face[0][0] if len(face) == 1 else None
        check(best is not None)
        bound = Q(2 * best[0] * self.clock[0], self.axis[0] * best[1] * self.source[0] * denom)
        return bound, position(self.p, corner) if corner is not None else None


def interpolate(p, location):
    values = [(location[k] - a) / (b - a) for k, (a, b) in p.parameters.items()]
    basis = [Q(1)]
    for x in values:
        basis = [u * t for u in basis for t in (1 - x, x)]
    return tuple(
        tuple(dot(basis, v) for v in zip(*row, strict=True)) for row in zip(*p.corners, strict=True)
    )


def witness(p, key, axis, where, expected):
    rows = interpolate(p, where)
    c = p.signals(axis, rows)
    i, j = p.pairs[key]
    b, d, e = c[p.source], c[i] - c[j], c[-1]
    check(e and abs(2 * b * d / e) == expected)
    return {
        "profile": p.describe(axis),
        "parameters": point(p, where),
        "source": str(b),
        "contrast": str(d),
        "variation": str(e),
        "signed_ratio": str(2 * b * d / e),
    }
