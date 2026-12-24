"""Independent determinant and polygon check, with no calls to the planner or LP."""

from fractions import Fraction as Q
from itertools import pairwise, product

from .campaign_inputs import BETA, ERR, FACTORS, TARGETS
from .latent_corners import corners, normal, plane, require
from .latent_inputs import LINES


def area(a, b, c):
    # Homogeneous coordinates, all denominators positive.
    x, y, d = a
    u, v, f = b
    w, z, g = c
    return x * (v * g - f * z) - y * (u * g - f * w) + d * (u * z - v * w)


def hull(points):
    def side(values):
        stack = []
        for p in values:
            while len(stack) >= 2 and area(stack[-2], stack[-1], p) <= 0:
                stack.pop()
            stack.append(p)
        return stack[:-1]

    ps = sorted(set(points), key=lambda p: (Q(p[0], p[2]), Q(p[1], p[2])))
    return side(ps) + side(reversed(ps))


def beta():
    # Tenths of Hz at 1.2 times the quoted statistical widths.
    a, b, c, d, total = [int(Q(t) * 10000) for t in BETA]
    e, f, g, h, width = [120 * n for n in ERR]
    b -= f
    c -= g
    extra = total + width - b - c
    require(0 < extra < 2 * min(f, g, width))
    triangle = [(b, c), (b + extra, c), (b, c + extra)]
    return [(x, y, z, t) for x, (y, z), t in product((a - e, a + e), triangle, (d - h, d + h))]


def polygon(label):
    masses, rows = corners(1)
    factors = FACTORS[label]
    x, y, z, a, b = [int(Q(factors[k]) * 1000) for k in ("nm411", "nm578", "nm436", *TARGETS)]
    inputs = []
    for k in TARGETS:
        _, values, errors = LINES[k]
        center, *ref = [int(Q(t) * 10) for t in values]
        inputs.append((center, ref, [int(Q(t) * 10) for t in errors[1:]]))
    (ca, va, ea), (cb, vb, eb) = inputs
    boundary = []
    signs = set()
    count = 0
    extra = beta()
    for m in masses:
        small = []
        p = {r: plane(m, r) for r in rows["nm411"] + rows["nm578"]}
        for first, second in product(rows["nm411"], rows["nm578"]):
            w = normal(p[first], second)
            for last in extra:
                count += 1
                det = sum(v * u for v, u in zip(w, last, strict=True))
                f = normal(p[second], last)
                g = normal(p[first], last)
                u = [x * i - y * j + z * k for i, j, k in zip(f, g, w, strict=True)]
                d, i, j, k = u
                require(d and det and sum(u))
                signs.add((d > 0, det > 0, sum(u) > 0))
                # Centers relative to the two published readings. Each of the
                # remaining two rows has only three independent raw readings.
                ra = (d - i, i - j, k)
                rb = (-i, -j, -k)
                ac = a * det - ca * d + sum(t * v for t, v in zip(ra, va, strict=True))
                bc = b * det - cb * d + sum(t * v for t, v in zip(rb, vb, strict=True))
                da = sum(abs(t) * e for t, e in zip(ra, ea, strict=True))
                db = sum(abs(t) * e for t, e in zip(rb, eb, strict=True))
                if d < 0:
                    ac, bc, d = -ac, -bc, -d
                small.extend((s, t, 10 * d) for s in (ac - da, ac + da) for t in (bc - db, bc + db))
            if len(small) >= 1024:
                small = hull(small)
        boundary = hull(boundary + small)
    require(len(signs) == 1 and count == 49152)
    return [(Q(x, d), Q(y, d)) for x, y, d in boundary], list(next(iter(signs)))


def extent(points, n):
    v = [n[0] * x + n[1] * y for x, y in points]
    return min(v), max(v)


def check_polygons(report):
    p, s = polygon("S39")
    q, t = polygon("TW")
    dirs = [(1, 0), (0, 1)]
    for poly in (p, q):
        dirs.extend((y - v, u - x) for (x, y), (u, v) in pairwise(poly + poly[:1]))

    def threshold(n):
        lo, hi = extent(p, n)
        a, b = extent(q, n)
        return max(0, lo - b, a - hi) / (2 * (abs(n[0]) * Q(67, 10) + abs(n[1]) * Q(157, 10)))

    require(threshold((1, 0)) == threshold((0, 1)) == 0)
    best = max(map(threshold, dirs))
    require(best == Q(report["plan"]["critical"]))
    simple = report["simplified"][0]
    w = tuple(Q(simple["weights"][k]) for k in TARGETS)
    require(threshold(w) == Q(simple["margin"]))
    origin = sum(v * Q(LINES[k][1][0]) for v, k in zip(w, TARGETS, strict=True))
    require(extent(p, w)[0] + origin == Q(simple["first_min"]))
    require(extent(q, w)[1] + origin == Q(simple["second_max"]))
    return {
        "training_vertices": 49152,
        "critical": str(best),
        "simple": str(threshold(w)),
        "signs": {"S39": s, "TW": t},
        "hulls": {k: [[str(x), str(y)] for x, y in ps] for k, ps in (("S39", p), ("TW", q))},
    }
