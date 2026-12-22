"""Finite programs on functions. Exact pricing over continuous convex shapes."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import comb, prod

from .contrast import dot
from .synthesis import vector


@dataclass(frozen=True)
class Law:
    scale: Q = Q(1)
    powers: tuple = ()

    def moment(self, n):
        return self.scale**n * prod(Q(j, j + n) for j in self.powers)

    def residues(self):
        # Partial fractions of product j/(s+j). A repeated pole would
        # require logarithms and is not part of this polynomial grammar.
        for j in self.powers:
            yield j, prod(Q(k, k - j) for k in self.powers if k != j)

    def name(self):
        ops = [] if self.scale == 1 else [f"S{self.scale}"]
        return " ".join(ops + [f"T{j}" for j in self.powers]) or "I"

    def describe(self):
        return {
            "scale": str(self.scale),
            "powers": list(self.powers),
            "partial_fractions": [[j, str(a)] for j, a in self.residues()],
            "moments": vector(self.moment(i) for i in (1, 2)),
            "inverse_powers": vector(self.inverse()),
        }

    def inverse(self):
        """Invert on a simple pole. Index zero holds the first power."""
        weights = [Q(1)]
        for j in self.powers:
            out = [Q(0)] * (len(weights) + 1)
            for p, w in enumerate(weights, 1):
                out[p - 1] += w * (1 - Q(p, j))
                out[p] += w * Q(p, j)
            weights = out
        if min(weights) < 0 or sum(weights) != 1:
            raise ArithmeticError("Не подтверждено разложение обратного оператора")
        return weights

    def source(self, inverse_mass_squared, x):
        u = inverse_mass_squared / self.scale
        if x is None:
            return inverse_mass_squared / self.moment(1)
        t = 1 / (1 + x * u)
        return sum(w * t**p for p, w in enumerate(self.inverse(), 1))


def generate(denominator, averages, depth):
    """Reduced scale, distinct commuting averages. Yield shortest words first."""
    scales = sorted({Q(p, q) for q in range(1, denominator + 1) for p in range(1, q + 1)})
    for size in range(depth + 1):
        for s in scales:
            count = size - int(s != 1)
            if count >= 0:
                for powers in combinations(range(1, averages + 1), count):
                    yield Law(s, powers)


@dataclass(frozen=True)
class Observation:
    target: bool
    x: Q | None  # None denotes the negative right derivative at zero.

    def knot(self, law):
        if self.x is None:
            return Q(0)
        return law.scale * self.x if self.target else self.x

    def polynomial(self, law, left):
        """Power basis in h on the section starting at left, for (h-x)₊."""
        if not self.target:
            law = Law()
        if self.x is None:
            return (law.moment(1),)
        x = self.x * law.scale
        if x <= left:
            return (-self.x * law.moment(1), Q(1))
        if not law.powers:
            return (Q(0),)
        # T_j (h-x)₊ = h^(j+1) / ((j+1) x^j) when 0 ≤ h ≤ x.
        coeff = [Q(0)] * (max(law.powers) + 2)
        for j, a in law.residues():
            coeff[j + 1] = a / ((j + 1) * x**j)
        return tuple(coeff)

    def evaluate(self, law, h):
        if h is None:
            return Q(int(self.x is not None))
        return sum(c * h**i for i, c in enumerate(self.polynomial(law, h)))


def bernstein(poly, a, b):
    """Coefficients of p(a+(b-a)t) in the Bernstein basis on [0,1]."""
    n = len(poly) - 1
    local = [
        (b - a) ** k * sum(poly[j] * comb(j, k) * a ** (j - k) for j in range(k, n + 1))
        for k in range(n + 1)
    ]
    return tuple(
        sum(local[k] * Q(comb(i, k), comb(n, k)) for k in range(i + 1)) for i in range(n + 1)
    )


def price(law, observations, weights, width):
    """A proof on the entire interval or an actual violated column.

    None in place of either a cut or a cover signals an unresolved sign.
    All subdivisions and sign checks use rationals, including the endpoints.
    """
    active = [(obs, p) for obs, p in zip(observations, weights, strict=True) if p]
    constant = dot(weights, (o.evaluate(law, None) for o in observations))
    if constant < 0:
        raise ArithmeticError("Пропущена постоянная кривая")
    breaks = sorted({Q(0), width, *(o.knot(law) for o, _ in active)})
    sections, cut = [], (Q(0), None)
    unresolved = False
    for a, b in pairwise(breaks):
        poly = [Q(0)] * (max(law.powers, default=0) + 2)
        for o, p in active:
            for i, c in enumerate(o.polynomial(law, a)):
                poly[i] += c * p
        while len(poly) > 1 and not poly[-1]:
            poly.pop()
        stack = [(a, b, 0)]
        while stack:
            l, r, level = stack.pop()
            controls = bernstein(poly, l, r)
            if min(controls) >= 0:
                sections.append(
                    {"at": vector([l, r]), "power": vector(poly), "controls": vector(controls)}
                )
                continue
            mid = (l + r) / 2
            # h = 0 is a limit only. Never add it as a generator.
            values = [(sum(v * mid**i for i, v in enumerate(poly)), mid), (controls[-1], r)]
            if l:
                values.append((controls[0], l))
            val, h = min(values)
            if val < 0:
                if val < cut[0]:
                    cut = val, h
            elif level < 18:
                stack.extend([(mid, r, level + 1), (l, mid, level + 1)])
            else:
                unresolved = True
    if cut[1] is not None or unresolved:
        return cut[1], None
    return None, {"constant": str(constant), "sections": sections}
