"""Exact finite translations of a two-angle matter response."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm

from .levels_models import number
from .shield_modes import check

ZERO = (0, 0)


def step(p, q, sgn=1):
    return p[0] + sgn * q[0], p[1] + sgn * q[1]


def words(modes, degree):
    """One minimum-degree monomial for each possibly nonconstant harmonic."""
    reached = {ZERO: ()}
    wave = [ZERO]
    for _ in range(degree):
        nxt = []
        for p in wave:
            for j, v in enumerate(modes, 1):
                for s in (1, -1):
                    t = step(p, v, s)
                    if t not in reached:
                        reached[t] = (*reached[p], s * j)
                        nxt.append(t)
        wave = nxt
    return reached


def rank_set(support, degree):
    """A certified lower bound from orthogonal columns of the evaluation matrix.

    This greedy extension need not find the largest set for arbitrary input.
    """
    ball = [p for p, t in support.items() if len(t) <= degree // 2]
    allowed = {p for p, t in support.items() if len(t) <= degree}
    result = list(ball)
    for p in support:
        if p not in allowed or p in ball:
            continue
        if all(step(p, q, -1) in allowed for q in result):
            result.append(p)
    return result


@dataclass(frozen=True)
class Group:
    a: int
    b: int
    k: int

    @property
    def order(self):
        return self.a * self.b

    @classmethod
    def parse(cls, d):
        check(isinstance(d, list) and len(d) == 3 and all(type(x) is int for x in d))
        a, b, k = d
        check(a > 0 and b > 0 and a * b <= 128 and 0 <= k < a)
        return cls(a, b, k)

    def record(self):
        return [self.a, self.b, self.k]

    def nodes(self):
        return [
            (Q(j, self.a), (Q(j * self.k, self.order) + Q(h, self.b)) % 1)
            for j in range(self.a)
            for h in range(self.b)
        ]

    def survives(self, freq):
        x, y = freq
        return y % self.b == 0 and (x * self.b + y * self.k) % self.order == 0


def schemes(n):
    for a in range(1, n + 1):
        if not n % a:
            for k in range(a):
                yield Group(a, n // a, k)


def search(freqs, floor, limit):
    tried = 0
    for n in range(floor, limit + 1):
        ok = []
        for group in schemes(n):
            tried += 1
            if not any(map(group.survives, freqs)):
                ok.append(group)
        if ok:
            return ok, tried
    return [], tried


@lru_cache(maxsize=128)
def cyclotomic(n):
    from sympy import Poly, Symbol, cyclotomic_poly

    z = Symbol("z")
    v = Poly(cyclotomic_poly(n, z), z)
    return tuple(int(x) for x in reversed(v.all_coeffs()))


def residual(nodes, weights, freq):
    """The normalized Fourier coefficient as a polynomial in one root of unity."""
    x, y = freq
    phases = [(x * a + y * b) % 1 for a, b in nodes]
    period = lcm(*(r.denominator for r in phases))
    check(period <= 512)
    p = [Q(0)] * period
    total = sum(weights)
    for t, w in zip(phases, weights, strict=True):
        p[int(period * t)] += w / total
    f = cyclotomic(period)
    while len(p) >= len(f):
        c = p.pop()
        if c:
            for j, v in enumerate(reversed(f[:-1]), 1):
                p[-j] -= c * v
    return period, p


def variation(group, changes):
    nodes = group.nodes()
    weights = [Q(1)] * len(nodes)
    check(isinstance(changes, dict) and changes and changes.keys() <= {"weights", "shifts"})
    for k, v in changes.items():
        check(isinstance(v, dict) and v)
        for key, value in v.items():
            check(isinstance(key, str) and len(key) <= 3 and key.isdecimal())
            index = int(key)
            check(0 <= index < len(nodes) and str(index) == key)
            if k == "weights":
                weights[index] = number(value)
            else:
                check(index > 0 and isinstance(value, list) and len(value) == 2)
                nodes[index] = tuple(number(x) % 1 for x in value)
    check(min(weights) >= 0 and weights[0] > 0)
    check(lcm(*(t.denominator for pair in nodes for t in pair)) <= 512)
    return nodes, weights


def outer(modes, ids):
    """Extreme harmonic terms. A shortest word uses no constant factors."""
    phase = Counter({ZERO: 1})
    for j in ids:
        tmp = Counter()
        for p, value in phase.items():
            for s in (-1, 1):
                tmp[step(p, modes[j], s)] += value
        phase = tmp
    return phase


def obstruction(modes, freq, word, nodes, weights):
    """Extract the nonzero coefficient of a shortest product of (1-cos)."""
    order = len(word)
    n = len(modes)
    powers = [word.count(j) + word.count(-j) for j in range(1, n + 1)]
    phase = outer(modes, [abs(j) - 1 for j in word])
    k = Q(phase[freq], (-2) ** order)
    h, r = residual(nodes, weights, freq)
    check(any(r) and k)
    return {
        "order": order,
        "harmonic": list(freq),
        "powers": powers,
        "word": list(word),
        "per_copy": str(k),
        "root_order": h,
        "mean_coefficient": list(map(str, (k * x for x in r))),
    }


def curvature(modes, frame, first, leading):
    """All mean Hessians at the first exposed order, without powers of the scale."""
    out = []
    degree = first["order"]
    allowed = set(map(tuple, leading))
    for ids in combinations_with_replacement(range(len(modes)), degree):
        terms = outer(modes, ids)
        surviving = sorted(allowed & terms.keys())
        if not surviving:
            continue
        h = [0, 0, 0]
        for p in surviving:
            x, y = (
                sum(a * b for a, b in zip(p, col, strict=True)) for col in zip(*frame, strict=True)
            )
            h[0] -= terms[p] * x * x
            h[1] -= terms[p] * x * y
            h[2] -= terms[p] * y * y
        check(h[0] + h[2] < 0)
        out.append(
            {
                "powers": [ids.count(j) for j in range(len(modes))],
                "mean_hessian": [str(Q(v, (-2) ** degree)) for v in h],
                "harmonics": list(map(list, surviving)),
            }
        )
    check(out and first["powers"] in [r["powers"] for r in out])
    return out


def analyze(spec, modes):
    d = spec["degree"]
    check(type(d) is int and 1 <= d <= 10)
    reached = words(modes, d + 1)
    needed = [p for p, w in reached.items() if 0 < len(w) <= d]
    columns = rank_set(reached, d)
    lower = len(columns)
    meta = {
        "degree": d,
        "required": len(needed),
        "columns": list(map(list, columns)),
        "minimum_at_least": lower,
    }
    if "scheme" in spec:
        check("budget" not in spec)
        group = Group.parse(spec["scheme"])
    else:
        budget = spec.get("budget", 96)
        check(type(budget) is int and 1 <= budget <= 128)
        best, tried = search(needed, lower, budget)
        meta.update(budget=budget, tried=tried, solutions=[t.record() for t in best])
        if not best:
            check("changes" not in spec)
            return meta | {"status": "insufficient" if budget < lower else "unresolved"}
        group = best[0]
    nodes = group.nodes()
    weights = [Q(1)] * len(nodes)
    if "changes" in spec:
        nodes, weights = variation(group, spec["changes"])
        survivors = [p for p in reached if p != ZERO and any(residual(nodes, weights, p)[1])]
    else:
        survivors = [p for p in reached if p != ZERO and group.survives(p)]
    upper = d + 1
    if survivors:
        p = survivors[0]
        first = obstruction(modes, p, reached[p], nodes, weights)
        upper = first["order"] - 1
        meta.update(
            first=first, leading=[list(v) for v in survivors if len(reached[v]) == upper + 1]
        )
    count = len({xy for xy, c in zip(nodes, weights, strict=True) if c})
    ok = upper >= d
    check(not ok or count >= lower)
    return meta | {
        "status": "cancelled" if ok else "exposed",
        "through": upper,
        "scheme": group.record(),
        "copies": count,
        "sharp": ok and count == lower,
        "nodes": [[str(x), str(y), str(c)] for (x, y), c in zip(nodes, weights, strict=True)],
    }
