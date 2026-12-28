"""Necessary bounds before any search, from a rise and a fall on one instrument."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, floor, isqrt

from .budget import minimum_ratio
from .hierarchy_fit import compile_rows
from .levels_models import number
from .mixing_cover import TAU_LO, Row, check


def reduce_series(spec, choices):
    """One-sided bounds after removing a common time and level origin."""
    table = compile_rows(spec)
    check(isinstance(choices, list) and 3 <= len(choices) <= 2 * len(table))
    selected = []
    for pair in choices:
        check(isinstance(pair, list) and len(pair) == 2)
        i, s = pair
        check(type(i) is int and 0 <= i < len(table) and type(s) is int and s in (-1, 1))
        t, l, h, a, b, g, _ = table[i]
        selected.append(Row(t, (h - l) / 2, a if s == 1 else b, s, g))
    base = selected[0]
    return [Row(r.t - base.t, r.width, r.y - base.y, r.side, r.group) for r in selected]


def rows(data):
    check(isinstance(data, dict))
    if "observations" in data:
        check(data.keys() == {"observations", "select"})
        return reduce_series(data["observations"], data["select"])
    check(
        data.keys() == {"contrasts"}
        and isinstance(data["contrasts"], list)
        and 3 <= len(data["contrasts"]) <= 384
    )
    return [Row.load(item) for item in data["contrasts"]]


@dataclass(frozen=True)
class Turn:
    p: Q
    q: Q
    a: Q
    b: Q
    gap: Q

    @classmethod
    def load(cls, table, indices):
        check(
            isinstance(indices, list)
            and len(indices) == 3
            and all(type(i) is int and 0 <= i < len(table) for i in indices)
        )
        i, j, k = (table[v] for v in indices)
        check(i.group == j.group == k.group and i.side == k.side == -j.side)
        u, v = j.side * (j.y - i.y), j.side * (j.y - k.y)
        l, h = j.t - i.t, k.t - j.t
        dl, dh = j.width + i.width, j.width + k.width
        check(
            l > dl and h > dh and u > 0 and v > 0,
            "Нужен строгий подъём и спад или спад и подъём в непересекающихся окнах",
        )
        a, b = l + dl, h + dh
        g = min((y * u + x * v) / (x + y) for x in (l - dl, a) for y in (h - dh, b))
        return cls(u / a, v / b, a, b, g)

    @property
    def beta(self):
        return 2 * self.gap / (self.a * self.b)

    def facts(self):
        return {k: str(v) for k, v in vars(self).items()} | {"curvature": str(self.beta)}


def limits(law):
    check(isinstance(law, dict) and law.keys() == {"period", "fraction", "gain"})
    t, f, g = (number(law[k]) for k in ("period", "fraction", "gain"))
    check(t > 0 and 0 <= f <= 1 and g > 0)
    return t, f * g


def domain(turn, period, energy):
    """A box in cycles/time. No upper mass or minimum period on input."""
    speed = energy * period / (2 * TAU_LO)
    r = {"energy": str(energy), "speed": str(speed), "status": "unresolved"}
    if 2 * speed < turn.p + turn.q:
        return r | {"status": "refuted", "by": "speed"}
    r["total_speed"] = str(2 * speed - min(turn.p, turn.q))
    if turn.beta <= energy:
        return r
    ratio = minimum_ratio(turn.beta / energy)
    product = energy / (TAU_LO**2 * (turn.gap - energy * turn.a * turn.b / 2))
    r.update(ratio=str(ratio), product=str(product))
    if ratio > product * period**2:
        return r | {"status": "refuted", "by": "product"}
    x = product * period**2 / ratio
    high = isqrt(x.numerator // x.denominator)
    if high * high < x:
        high += 1
    box = [1 / period, high / period, floor(ratio) / period, ceil(product * period**2) / period]
    return r | {"box": list(map(str, box))}


def scenario(spec):
    check(
        isinstance(spec, dict)
        and {"data", "turn", "law", "jump"}
        <= spec.keys()
        <= {"data", "turn", "law", "jump", "geometry", "certificate"}
    )
    table = rows(spec["data"])
    turn = Turn.load(table, spec["turn"])
    t, e = limits(spec["law"])
    jump = None if spec["jump"] == "free" else number(spec["jump"])
    check(jump is None or jump >= 0)
    generator = None
    norms = {"model": Q(1)}
    if "geometry" in spec:
        from .reciprocity_modes import generate

        _, generator = generate(spec["geometry"])
        norms = {
            k: max(abs(Q(v)) for v in entry["clock"]) for k, entry in generator["profiles"].items()
        }
    check(norms)
    models = {k: domain(turn, t, e * v) | {"norm": str(v)} for k, v in norms.items()}
    return table, turn, jump, generator, models


def hardest(models):
    return max(models.values(), key=lambda model: Q(model["energy"]))
