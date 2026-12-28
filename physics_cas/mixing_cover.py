"""Integer checks on frequency boxes for two rotated normal modes.

Each cut removes a free line. No lower bound is inferred from a grid search.
The vertex tests include explicit allowances for interpolation and trig errors.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import floor, gcd, lcm

from .levels_models import number
from .tone_data import PI, UNIT, trig

TAU_LO = 2 * PI
TAU_HI = TAU_LO + Q(2, 10**20)
SCALE = UNIT**2


def check(ok, why="Проверьте постановку задачи mixing"):
    if not ok:
        raise ValueError(why)


@dataclass(frozen=True)
class Row:
    t: Q
    width: Q
    y: Q
    side: int
    group: str

    @classmethod
    def load(cls, row):
        check(isinstance(row, list) and len(row) == 5)
        t, d, y = map(number, row[:3])
        s, g = row[3:]
        check(type(s) is int and s in (-1, 1) and isinstance(g, str) and g and d >= 0)
        return cls(t, d, y, s, g)

    def record(self):
        return [str(self.t), str(self.width), str(self.y), self.side, self.group]


def integral(xs):
    scale = lcm(*(v.denominator for v in xs))
    z = [int(v * scale) for v in xs]
    g = gcd(*z)
    check(g > 0)
    return tuple(v // g for v in z)


def balance(rows, weights, i, j):
    """Adjust only two entries to annihilate 1 and t over the rationals."""
    check(i != j and len(weights) == len(rows))
    d = rows[j].t - rows[i].t
    check(d)
    v = list(map(Q, weights))
    v[i] = v[j] = Q(0)
    v[j] = -sum((r.t - rows[i].t) * w for r, w in zip(rows, v, strict=True)) / d
    v[i] = -sum(v)
    return integral(v)


def cost(rows, weights, speed, jump):
    """The observation side of one contrast at window midpoints."""
    check(len(rows) == len(weights) and all(type(w) is int for w in weights))
    check(any(weights) and not sum(weights))
    pairs = list(zip(rows, weights, strict=True))
    check(all(w * r.side >= 0 for r, w in pairs) and not sum(w * r.t for r, w in pairs))
    charges = {}
    for r, w in pairs:
        charges[r.group] = charges.get(r.group, 0) + w
    total = sum((w * r.y - abs(w) * r.width * speed for r, w in pairs), Q(0))
    credit = sum(max(0, x) for x in charges.values())
    if jump is None:
        check(credit == 0)
        jump = Q(0)
    return total - credit * jump


@lru_cache(maxsize=16384)
def vector(t):
    x, y, error = trig(t % 1)
    check(error <= Q(2, UNIT))
    a, b = x * UNIT, y * UNIT
    check(a.denominator == b.denominator == 1)
    return a.numerator, b.numerator


@lru_cache(maxsize=4096)
def grid(times, rate):
    return tuple(vector(t * rate) for t in times)


def self_block(vs, weights):
    a = b = c = 0
    for (x, y), w in zip(vs, weights, strict=True):
        a += w * x * x
        b += w * x * y
        c += w * y * y
    return a, b, c


def mixed_block(us, vs, weights):
    a = b = c = d = 0
    for (x, y), (p, q), w in zip(us, vs, weights, strict=True):
        a += w * x * p
        b += w * x * q
        c += w * y * p
        d += w * y * q
    return a, b, c, d


@lru_cache(maxsize=32)
def polygon(n):
    """Adjacent tangent intersections on the unit upper semicircle."""
    check(type(n) is int and 2 <= n <= 512)
    return tuple(
        ((s + t) * n, n * n - s * t, n * n + s * t)
        for j in range(n)
        for s, t in [(2 * j - n, 2 * j + 2 - n)]
    )


def positive(a, b, c, d, e, f, g, h, i, j):
    """Matrix with rows (a,b,g,h), (b,c,i,j), (g,i,d,e), (h,j,e,f)."""
    u = a * c - b * b
    if a <= 0 or u <= 0:
        return False
    v = u * d - (c * g * g - 2 * b * g * i + a * i * i)
    if v <= 0:
        return False
    z = u * f - (c * h * h - 2 * b * h * j + a * j * j)
    w = u * e - (c * g * h - b * (g * j + h * i) + a * i * j)
    return v * z > w * w


def covers_vertex(left, right, U, V, C, n):
    return supports(left, right, U, V, C, polygon(n))


def supports(left, right, U, V, C, directions):
    a, b, c = U
    d, e, f = V
    g, h, i, j = C
    return all(
        positive(
            left * r - a * p,
            -b * p,
            left * r - c * p,
            right * r + d * p,
            e * p,
            right * r + f * p,
            -g * q,
            -h * q,
            -i * q,
            -j * q,
        )
        for p, q, r in directions
    )


@dataclass(frozen=True)
class Cut:
    weights: tuple
    times: tuple
    bound: Q
    scale: Q
    error: Q
    moment: Q

    @classmethod
    def make(cls, rows, weights, speed, jump, energy):
        y = cost(rows, weights, speed, jump)
        return cls.from_bound(tuple(r.t for r in rows), weights, y, energy)

    @classmethod
    def from_bound(cls, times, weights, y, energy):
        """Enclose a linear functional after eliminating any nuisance parameters."""
        check(y > 0 and energy > 0 and len(times) == len(weights))
        total = sum(map(abs, weights))
        trig_error = Q(5 * total, UNIT)
        moment = sum(abs(w) * t * t for w, t in zip(weights, times, strict=True))
        return cls(
            tuple(weights), times, y, 2 * y * TAU_LO**2 / energy, trig_error, moment * TAU_HI**2 / 8
        )

    def vertices(self, box):
        a, b, c, d = box
        check(0 < a <= b and 0 < c <= d)
        # Interpolate the unscaled 4x4 inequality. Second derivatives of
        # vv^T have norm 2*t^2 in angular frequency, those of uv^T have norm t^2.
        da, db = (b - a) ** 2, (d - c) ** 2
        cross = self.error + self.moment * (da + db)
        left = self.error + 2 * self.moment * da + cross * a / c + self.scale * da / 4
        right = self.error + 2 * self.moment * db + cross * c / a + self.scale * db / 4
        out = []
        for rates, slack in (((a, b), left), ((c, d), right)):
            values = []
            for x in rates:
                t = grid(self.times, x)
                y = floor((self.scale * x * x - slack) * SCALE)
                values.append((y, t, self_block(t, self.weights)))
            out.append(values)
        for u, xx, aa in out[0]:
            for v, yy, bb in out[1]:
                yield u, v, aa, bb, mixed_block(xx, yy, self.weights)

    def covers(self, box, n):
        return all(covers_vertex(*vertex, n) for vertex in self.vertices(box))


def split(box, mark):
    check(type(mark) is int and mark in (-1, -2))
    a, b, c, d = box
    if mark == -1:
        return (a, (a + b) / 2, c, d), ((a + b) / 2, b, c, d)
    return (a, b, c, (c + d) / 2), (a, b, (c + d) / 2, d)


def leaves(box, tree, count):
    """Read a full binary tree in prefix order, with no unassigned rectangles."""
    check(isinstance(tree, list) and 1 <= len(tree) <= 32767)
    pending = [(box, 0)]
    visited = set()
    result = []
    for token in tree:
        check(pending and type(token) is int and -2 <= token < count)
        cell, depth = pending.pop()
        if token < 0:
            check(depth < 48)
            u, v = split(cell, token)
            pending.extend([(v, depth + 1), (u, depth + 1)])
        else:
            visited.add(token)
            result.append((cell, depth, token))
    check(not pending and len(visited) == count, "Неполное покрытие или неиспользованный контраст")
    return result


def endpoints(table, selected, curvature):
    """Each signed observation also holds at ONE relaxed endpoint.

    Interpolation of the full signal, including the drift, costs B*width²/2.
    Endpoint choices are independent, so all joint choices must be covered.
    """
    for signs in product((-1, 1), repeat=len(selected)):
        values = list(table)
        for i, s in zip(selected, signs, strict=True):
            r = table[i]
            values[i] = Row(
                r.t + s * r.width, Q(0), r.y - r.side * curvature * r.width**2 / 2, r.side, r.group
            )
        yield values


def refine(table, cut, speed, jump, energy, box, count):
    check(type(count) is int and 0 <= count <= 6)
    if count == 0:
        return ()
    w = cut.weights
    # Up to six most expensive time uncertainties. Sorting only chooses the proof.
    support = [i for i, v in enumerate(w) if v]
    selected = sorted(
        (i for i in support if table[i].width), key=lambda i: -abs(w[i]) * table[i].width
    )[:count]
    if not selected:
        return ()
    r = box[3] / box[0]
    check(r >= 1)
    curvature = energy * (r + 1 / r) / 2
    out = []
    i = min(support, key=lambda j: table[j].t)
    j = max(support, key=lambda j: table[j].t)
    for variant in endpoints(table, selected, curvature):
        try:
            out.append(Cut.make(variant, balance(variant, w, i, j), speed, jump, energy))
        except ValueError:
            return ()
    return tuple(out)


def verify(table, jump, model, spec):
    check(isinstance(spec, dict) and spec.keys() == {"weights", "tree", "sides", "refine"})
    n = spec["sides"]
    check(type(n) is int and 2 <= n <= 512)
    sets = spec["weights"]
    check(isinstance(sets, list) and 1 <= len(sets) <= 2048)
    cuts = []
    for w in sets:
        check(isinstance(w, list) and all(type(x) is int and abs(x).bit_length() <= 512 for x in w))
        cuts.append(Cut.make(table, w, Q(model["total_speed"]), jump, Q(model["energy"])))
    box = tuple(map(Q, model["box"]))
    cells = leaves(box, spec["tree"], len(cuts))
    check(type(spec["refine"]) is int and 0 <= spec["refine"] <= 6)
    deep = {}
    tests = 0
    use = []
    for piece, _, i in cells:
        if cuts[i].covers(piece, n):
            tests += 1
            continue
        if i not in deep:
            deep[i] = refine(
                table,
                cuts[i],
                Q(model["total_speed"]),
                jump,
                Q(model["energy"]),
                box,
                spec["refine"],
            )
        children = deep[i]
        check(
            children and all(child.covers(piece, n) for child in children),
            "Контраст не исключает весь прямоугольник частот",
        )
        tests += len(children)
        use.append(len(children))
    return {
        "leaves": len(cells),
        "depth": max(t for _, t, _ in cells),
        "matrices": 4 * n * tests,
        "refined": len(use),
        "contrasts": [str(c.bound / sum(map(abs, c.weights))) for c in cuts],
    }
