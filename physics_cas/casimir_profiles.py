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
    shift: tuple = (Q(0), Q(0))

    def record(self):
        row = {
            "scheme": self.group.record(),
            "weight": self.weight,
            "square": [str(self.a), str(self.b)],
            "waves": [[u, v, h, k, str(c)] for u, v, h, k, c in self.terms],
        }
        if any(self.shift):
            row["shift"] = list(map(str, self.shift))
        return row

    @classmethod
    def parse(cls, d, limit):
        base = {"scheme", "weight", "square", "waves"}
        check(isinstance(d, dict) and base <= d.keys() <= base | {"shift"})
        g = Group.parse(d["scheme"])
        offset = d.get("shift", [0, 0])
        check(isinstance(offset, list) and len(offset) == 2)
        shift = tuple(map(number, offset))
        check(
            all(0 <= q < 1 for q in shift) and tuple(2 * q % 1 for q in shift) in g.nodes(),
            "Сдвиг должен сохранять обращение углов",
        )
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
        return cls(g, p, a, b, tuple(terms), shift)

    def amplitude(self, x):
        return Box(root(self.a - self.b * x.hi).lo, root(self.a - self.b * x.lo).hi)

    def envelope(self, r):
        return root(self.a).hi * sum(abs(c) for *_, c in self.terms) * r**self.weight

    def speed(self, direction):
        if len(direction) == 4:
            return max(self.speed(direction[:2]), self.speed(direction[2:]))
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


def harmonics(block, order):
    """Fourier convolution with an optional translated phase group."""
    g = block.group
    n = g.order
    c = defaultdict(Q)
    for u, v, h, k, w in block.terms:
        offset = 2 * n * (h * block.shift[0] + k * block.shift[1])
        check(offset.denominator == 1)
        for e in (-1, 1):
            c[
                e * u, e * v, e * (h * g.b + k * g.k) % n, e * k % g.b, e * int(offset) % (2 * n)
            ] += w / 2
    v = {(0, 0, 0, 0, 0): Q(1)}
    for _ in range(order // block.weight):
        z = defaultdict(Q)
        for (u1, v1, i1, j1, z1), a in v.items():
            for (u2, v2, i2, j2, z2), b in c.items():
                z[u1 + u2, v1 + v2, (i1 + i2) % n, (j1 + j2) % g.b, (z1 + z2) % (2 * n)] += a * b
        v = {m: t for m, t in z.items() if t}
        survived = defaultdict(Q)
        for (u, w, i, j, t), value in v.items():
            if i or j:
                continue
            check(t in (0, n))
            survived[u, w] += n * value if not t else -n * value
        yield tuple((u, w, a) for (u, w), a in survived.items() if a)


@lru_cache(maxsize=192)
def powers(block, order):
    """Collect the value and UU, UV, VV derivatives. Inversion kills both gradients."""
    out = []
    for rows in harmonics(block, order):
        values = [Q(0)] * 4
        for u, w, a in rows:
            values[0] += a
            values[1] -= a * u * u
            values[2] -= a * u * w
            values[3] -= a * w * w
        out.append(tuple(values))
    return tuple(out)


def bilinear(direction, h11, h12, h22):
    # For mixed partials, make exact cancellations before any rounding.
    u, v = direction[:2]
    a, b = direction[-2:]
    return h11 * u * a + h12 * (u * b + v * a) + h22 * v * b


def traces(blocks, x, direction, order):
    val, curv = {}, {}
    witness = []
    for index, block in enumerate(blocks):
        a = block.amplitude(x)
        for k, (c, h11, h12, h22) in enumerate(powers(block, order), 1):
            d = k * block.weight
            e = bilinear(direction, h11, h12, h22)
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
