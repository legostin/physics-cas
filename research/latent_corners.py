"""Independent determinant check on raw measurement boxes, without a linear solver."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm

from .latent_inputs import LIGHT, LINES, MASS


def require(ok):
    if not ok:
        raise ArithmeticError("Не совпали определители на границах")


def corners(k):
    # Work in tenths of a hertz. Transform endpoints from the published pairs
    # directly. Keep one common denominator for each nuclear-mass row.
    signs = list(product((-1, 1), repeat=4))
    rows = {}
    for name, (frame, vals, err) in LINES.items():
        y, e = ([int(10 * Q(v)) for v in array] for array in (vals, err))
        points = []
        for mask in signs:
            a, b, c, d = [v + k * q * s for v, q, s in zip(y, e, mask, strict=True)]
            if frame == "identity":
                points.append((a, b, c, d))
            if frame == "ref174":
                points.append((a - b, b - c, c, -d))
            if frame == "ono":
                points.append((a, b - c, c, d))
        rows[name] = points
    masses = []
    for mask in signs:
        v = [1 / (Q(y) + s * Q(4 * k, 10**12)) for y, s in zip(MASS, mask, strict=True)]
        a, b, c, d = [x - 1 for x in v]
        common = lcm(*(x.denominator for x in (a, b, c, d)))
        masses.append(tuple(int(x * common) for x in (a - b, b, -c, c - d)))
    return masses, rows


def plane(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a * f - b * e, a * g - c * e, a * h - d * e, b * g - c * f, b * h - d * f, c * h - d * g


def normal(p, z):
    a, b, c, d, e, f = p
    i, j, k, l = z
    return (
        -d * l + e * k - f * j,
        b * l - c * k + f * i,
        -a * l + c * j - e * i,
        a * k - b * j + d * i,
    )


def dets(m, x, y, z):
    for u in x:
        pair = plane(m, u)
        for v in y:
            a, b, c, d = normal(pair, v)
            for i, j, k, l in z:
                yield a * i + b * j + c * k + d * l


def sparse(k):
    masses, rows = corners(k)
    possible = []
    for triple in combinations(sorted(rows), 3):
        plus = minus = False
        for m in masses:
            vals = list(dets(m, *(rows[key] for key in triple)))
            plus |= max(vals) >= 0
            minus |= min(vals) <= 0
        if plus and minus:
            possible.append(list(triple))
    return possible


def threshold():
    masses, rows = corners(1)
    names = list(LIGHT)[1:]
    r, s, t, w = (rows[key] for key in names)
    a, b, c, d = [(-1) ** (j + 1) * int(1000 * Q(LIGHT[key])) for j, key in enumerate(names)]
    best = (1, 1)
    low = high = None
    sign = slope = 0
    checked = 0
    for m in masses:
        # Cache the four 4x4 minors for the 16^4 settings of the optical rows.
        first = [a * x for x in dets(m, s, t, w)]
        second = [b * x for x in dets(m, r, t, w)]
        third = [c * x for x in dets(m, r, s, w)]
        last = [d * x for x in dets(m, r, s, t)]
        for i, j, k in product(range(16), repeat=3):
            d4 = last[256 * i + 16 * j + k]
            start = []
            for l in range(16):
                d1 = first[256 * j + 16 * k + l]
                d2 = second[256 * i + 16 * k + l]
                d3 = third[256 * i + 16 * j + l]
                val = d1 + d2 + d3 + d4
                den = abs(d1) + abs(d2) + abs(d3) + abs(d4)
                sign = sign or (1 if val > 0 else -1)
                require(sign * val > 0)
                checked += 1
                if abs(val) * best[1] < best[0] * den:
                    best = abs(val), den
                # Holding out the first reading of the 431 nm transition.
                if l < 8:
                    start.append(val)
                else:
                    y0 = start[l - 8]
                    diff = val - y0
                    slope = slope or (1 if diff > 0 else -1)
                    require(slope * diff > 0)
                    # Root in units of the distance between the two endpoints.
                    num = -slope * y0
                    div = abs(diff)
                    if low is None or num * low[1] < div * low[0]:
                        low = num, div
                    if high is None or num * high[1] > div * high[0]:
                        high = num, div
    central = Q(LINES["nm431"][1][0])
    err = Q(LINES["nm431"][2][0])
    forecast = [str(central - err + 2 * err * Q(*pair)) for pair in (low, high)]
    return {"vertices": checked, "radius": str(Q(*best)), "forecast": forecast}
