"""Frequency and phase boxes for arbitrary time weighting inside each window.

A single free amplitude and a single level connect the entire time series.
All arithmetic for row and amplitude separation is rational or integer.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import floor

from .casimir_shells import check
from .mixing_cover import TAU_LO

UNIT = 10**10
TAU = floor(UNIT * TAU_LO)


@lru_cache(maxsize=65536)
def cosine_upper(angle):
    """Upper bound times UNIT, for an angle rounded down in [0, pi].

    The even Taylor sum through degree 20 is an upper bound by the
    alternating remainder. Evaluate its numerator with a single final division.
    """
    check(type(angle) is int and 0 <= 2 * angle <= TAU)
    value = den = 1
    x = angle**2
    for k in range(20, 0, -2):
        den *= k * (k - 1) * UNIT**2
        value = den - x * value
    return min(UNIT, -((-UNIT * value) // den))


def crest(center, radius):
    """Upper bound on cos, in turns. Half a turn switches the row sign."""
    check(radius >= 0)
    d = abs(center - round(center)) - radius
    return UNIT if d <= 0 else cosine_upper(floor(d * TAU))


@dataclass(frozen=True)
class Band:
    period: tuple
    limit: Q
    drive: Q
    error: Q
    origin: Q

    def record(self):
        return {
            "period": list(map(str, self.period)),
            "amplitude": str(self.limit),
            "drive": str(self.drive),
            "error": str(self.error),
            "origin": str(self.origin),
        }

    def domain(self):
        return Q(1) / self.period[1], Q(1) / self.period[0], Q(0), Q(1)


def divide(box, pivot):
    """Bisect either the frequency or the phase in turns."""
    f, h, x, y = box
    if (h - f) * pivot > y - x:
        return (f, (f + h) / 2, x, y), ((f + h) / 2, h, x, y)
    return (f, h, x, (x + y) / 2), (f, h, (x + y) / 2, y)


@dataclass(frozen=True)
class Test:
    index: int
    dt: Q
    width: Q
    turn: Q
    base: Q
    flat: int
    cost: Q


def tests(rows, band, slopes, spread):
    # Recenter the free affine background at the phase anchor. Widen
    # each row independently, even when the calibration is shared.
    sections = {1: [], -1: []}
    for i, r in enumerate(rows):
        d = r.t - band.origin
        u = r.side
        slack = max(b * u * d + abs(b) * r.width for b in slopes)
        v = u * r.y - slack - spread / 2
        entry = Test(
            i,
            d,
            r.width,
            Q(1 - u, 4),
            v - band.error,
            floor(UNIT * (v - band.limit)),
            (abs(d) + r.width) * band.drive / TAU_LO,
        )
        sections[u].append(entry)
    return tuple(tuple(v) for v in sections.values())


def lines(table, box):
    """Return integer affine lower bounds on a and -a at the anchor.

    Each row gives a constant lower bound and one affine in the unknown
    amplitude. Codes 2*i and 2*i+1 refer to these two bounds.
    """
    f, h, p, u = box
    rate = (f + h) / 2
    phase = (p + u) / 2
    df = (h - f) / 2
    dp = (u - p) / 2
    v = []
    for side in table:
        hull = []
        for r in side:
            y = floor(UNIT * (r.base - r.cost / f))
            a = rate * r.dt + phase + r.turn
            w = df * abs(r.dt) + dp + h * r.width
            c = crest(a, w)
            hull.append((r.flat, 0, 2 * r.index))
            hull.append((y, c, 2 * r.index + 1))
        v.append(hull)
    return v


def bound(witness, B):
    """One nonpositive test or two opposing tests cut all amplitudes [0,B].

    Pairs impose d <= c*A. Return a lower bound on the violation of
    at least one such inequality, in grid units.
    """
    check(1 <= len(witness) <= 2)
    d, c, *_ = witness[0]
    if len(witness) == 1:
        return d - max(0, c * B)
    y, v, *_ = witness[1]
    check(c > 0 and v <= 0)
    return Q(y * c - v * d, c - v)


def conflict(families, B):
    """Walk from the smallest remaining amplitude to the next active bound.

    Each step either rules out the interval, exhibits a feasible amplitude
    for the relaxation, or removes a distinct positive-slope inequality.
    """
    pos, neg = families
    n = 0
    u = 1
    lower = None
    for _ in range(len(pos) * len(neg) + 1):

        def value(row, u=u, n=n):
            return u * row[0] - n * row[1]

        a, b, i = max(pos, key=value)
        x, y, j = max(neg, key=value)
        d, c = a + x, b + y
        if u * d <= n * c:
            return None
        pair = (d, c, i, j)
        if c <= 0 or d > c * B:
            proof = (pair,) if d > max(0, c * B) else (lower, pair)
            check(bound(proof, B) > 0)
            return proof
        lower = pair
        n, u = d, c
    raise ValueError("Не замкнулся интервал амплитуд")


def decode(domain, pivot, path):
    b = domain
    for bit in path:
        check(bit in "01")
        b = divide(b, pivot)[int(bit)]
    return b


@lru_cache(maxsize=64)
def cover(rows, band, slopes, spread, pivot, limit):
    """Every terminal box carries a contradiction or an explicit open status."""
    table = tests(rows, band, slopes, spread)
    stack = [(band.domain(), "")]
    cells = []
    while stack:
        box, path = stack.pop()
        proof = conflict(lines(table, box), band.limit)
        if proof:
            cells.append((path, proof))
        elif len(path) >= 48 or len(cells) + len(stack) + 2 > limit:
            return tuple(cells), path
        else:
            left, right = divide(box, pivot)
            stack.extend(((right, path + "1"), (left, path + "0")))
    return tuple(cells), None


def run(rows, band, slopes, spread, pivot, limit):
    cells, path = cover(rows, band, slopes, spread, pivot, limit)
    data = {
        "band": band.record(),
        "status": "excluded" if path is None else "open",
        "cells": [[p, [list(z) for z in proof]] for p, proof in cells],
    }
    if cells:
        data["margin"] = str(min(Q(bound(w, band.limit), UNIT) for _, w in cells))
    if path is not None:
        data["unresolved"] = {
            "path": path,
            "box": list(map(str, decode(band.domain(), pivot, path))),
        }
    return data
