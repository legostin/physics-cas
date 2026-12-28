"""Power sums of translated Fourier profiles and their angular Hessians."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from .casimir_shells import GRID, check
from .evolve_model import outward, point, root
from .levels_models import number
from .shield_fourier import Group
from .vacuum_series import Box

ZERO = point(Q(0))
ONE = point(Q(1))


@dataclass(frozen=True)
class Block:
    # z^weight * sqrt(a-b*lambda²) * sum c cos(uU+vV+2π(h alpha_i+k beta_i)).
    # The formal z is set to lambda only after extracting coefficients.
    group: Group
    weight: int
    a: Q
    b: Q
    terms: tuple

    def record(self):
        return {
            "scheme": self.group.record(),
            "weight": self.weight,
            "square": [str(self.a), str(self.b)],
            "waves": [[u, v, h, k, str(c)] for u, v, h, k, c in self.terms],
        }

    @classmethod
    def parse(cls, d, limit):
        check(isinstance(d, dict) and d.keys() == {"scheme", "weight", "square", "waves"})
        g = Group.parse(d["scheme"])
        p = d["weight"]
        check(type(p) is int and 1 <= p <= 4)
        check(isinstance(d["square"], list) and len(d["square"]) == 2)
        a, b = map(number, d["square"])
        check(b >= 0 and a > b * limit)
        check(isinstance(d["waves"], list) and 1 <= len(d["waves"]) <= 4)
        terms = []
        for row in d["waves"]:
            check(isinstance(row, list) and len(row) == 5)
            u, v, h, k, c = row
            check(all(type(t) is int and abs(t) <= 64 for t in row[:4]))
            w = number(c)
            check(w)
            check(not (u or v) or not g.survives((h, k)), "Объём зависит от углов")
            terms.append((u, v, h, k, w))
        check(sum(bool(u or v or h or k) for u, v, h, k, _ in terms) <= 3)
        return cls(g, p, a, b, tuple(terms))

    def amplitude(self, x):
        return Box(root(self.a - self.b * x.hi).lo, root(self.a - self.b * x.lo).hi)

    def envelope(self, r):
        return root(self.a).hi * sum(abs(c) for *_, c in self.terms) * r**self.weight

    def speed(self, direction):
        i, j = direction
        return max(Q(abs(i * u + j * v), self.weight) for u, v, *_ in self.terms)


def active(g):
    return Block(
        g, 2, Q(1), Q(0), ((0, 0, 0, 0, Q(-1)), (1, 0, 1, 0, Q(1, 2)), (0, 1, 0, 1, Q(1, 2)))
    )


def cyclic(n, p, r, t, h):
    return Block(
        Group(p, 1, h), 1, Q(2, p), Q(n, 4 * p), ((r, 0, 1, 0, Q(1, r)), (0, t, 0, 1, Q(1, t)))
    )


def ring(n, p, w, axis):
    i, j = (w, 0) if axis == 0 else (0, w)
    return Block(Group(p, 1, 0), 1, Q(2, p), Q(n, 4 * p), ((i, j, 1, 0, Q(1, w)),))


def torus_blocks(data):
    check(data["status"] == "embedded")
    g = Group.parse(data["input"]["scheme"])
    blocks = [active(g)]
    if "extra" in data["kinetic"]:
        a = data["kinetic"]["extra"]
        blocks.append(cyclic(g.order, a["size"], *a["wind"], a["slope"]))
    return tuple(blocks)


@lru_cache(maxsize=192)
def powers(block, order):
    """Fourier convolution with phases represented by two residue classes.

    Keep all four real second-jet entries (value, UU, UV, VV).
    Odd first derivatives vanish by inversion of the entire finite group.
    """
    g = block.group
    n = g.order
    c = defaultdict(Q)
    for u, v, h, k, w in block.terms:
        for e in (-1, 1):
            c[e * u, e * v, e * (h * g.b + k * g.k) % n, e * k % g.b] += w / 2
    v = {(0, 0, 0, 0): Q(1)}
    out = []
    for _ in range(order // block.weight):
        z = defaultdict(Q)
        for (u1, v1, i1, j1), a in v.items():
            for (u2, v2, i2, j2), b in c.items():
                z[u1 + u2, v1 + v2, (i1 + i2) % n, (j1 + j2) % g.b] += a * b
        v = {m: t for m, t in z.items() if t}
        rows = [(u, w, n * a) for (u, w, i, j), a in v.items() if not (i or j)]
        values = [Q(0)] * 4
        for u, w, a in rows:
            values[0] += a
            values[1] -= a * u * u
            values[2] -= a * u * w
            values[3] -= a * w * w
        out.append(tuple(values))
    return tuple(out)


def traces(blocks, x, direction, order):
    val, curv = {}, {}
    witness = []
    u, v = direction
    for index, block in enumerate(blocks):
        a = block.amplitude(x)
        for k, (c, h11, h12, h22) in enumerate(powers(block, order), 1):
            d = k * block.weight
            e = h11 * u**2 + 2 * h12 * u * v + h22 * v**2
            if e:
                witness.append((d, index, k, e))
            for table, t in ((val, c), (curv, e)):
                if t:
                    key = (d, k)
                    table[key] = outward(table.get(key, ZERO) + a.power(k).scale(t), GRID)
    return val, curv, sorted(witness)


def partitions(val, curv, order):
    """Coefficients of exp(sum L_k P_k) times sum L_k P_k''.

    Products of L_k commute. The storage key is the sorted list of k.
    """
    layer = {(d, (k,)): v for (d, k), v in curv.items()}
    result = layer.copy()
    step = 1
    while layer:
        nxt = {}
        for (d, parts), v in layer.items():
            for (i, j), w in val.items():
                if d + i > order:
                    continue
                key = (d + i, tuple(sorted((*parts, j))))
                nxt[key] = outward(nxt.get(key, ZERO) + (v * w).scale(Q(1, step)), GRID)
        for key, v in nxt.items():
            result[key] = result.get(key, ZERO) + v
        layer = nxt
        step += 1
    return result
