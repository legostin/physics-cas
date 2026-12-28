"""Spectral identities on exact rational disks in the complex plane."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise
from math import isqrt

from .levels_models import number
from .spectral_relations import check

NAMES = ("Xa", "Xb", "Xc", "Ya", "Yb", "Yc")


@dataclass(frozen=True)
class Disk:
    re: Q
    im: Q = Q(0)
    radius: Q = Q(0)

    @classmethod
    def read(cls, data):
        check(isinstance(data, list) and len(data) == 3)
        z = cls(*map(number, data))
        check(z.radius >= 0)
        return z

    @property
    def squared(self):
        return self.re**2 + self.im**2

    def length(self, upper):
        z = self.squared
        m = 10**18
        k = isqrt(z.numerator * m**2 // z.denominator)
        if upper and k * k < z * m * m:
            k += 1
        return Q(k, m)

    def __add__(self, b):
        return Disk(self.re + b.re, self.im + b.im, self.radius + b.radius)

    def __sub__(self, b):
        return Disk(self.re - b.re, self.im - b.im, self.radius + b.radius)

    def __mul__(self, b):
        e = self.radius * b.length(True) + b.radius * self.length(True) + self.radius * b.radius
        return Disk(self.re * b.re - self.im * b.im, self.re * b.im + self.im * b.re, e)

    def conjugate(self):
        return Disk(self.re, -self.im, self.radius)

    def record(self):
        return [str(self.re), str(self.im), str(self.radius)]

    def away(self):
        return self.radius**2 < self.squared


@dataclass(frozen=True)
class Node:
    op: str
    args: tuple
    value: Disk

    def __add__(self, b):
        return Node("merge", (self, b), self.value + b.value)

    def __sub__(self, b):
        return Node("subtract", (self, b), self.value - b.value)

    def __mul__(self, b):
        return Node("multiply", (self, b), self.value * b.value)

    def bar(self):
        return Node("reflect", (self,), self.value.conjugate())


def constant(n):
    return Node("number", (n,), Disk(Q(n)))


def defect(a, b, c, u, v, w):
    return a * c * v - constant(2) * a * b * w + b * c * u


def condition(values, collision):
    a, b, c, u, v, w = (Node("input", (k,), values[k]) for k in NAMES)
    d = defect(a, b, c, u, v, w)
    if not collision:
        return d
    g = c * v - b * w
    return b.bar() * (d * d) - b * (c.bar() * c.bar()) * (g * g)


def phases(values, collision):
    a, b, c, u, v, w = (Node("input", (k,), values[k]) for k in NAMES)
    # Each nonmerged pair shares a complex phase up to a real factor.
    tests = {"fast": v * b.bar(), "sum": w * c.bar()}
    if not collision:
        tests["slow"] = u * a.bar()
        tests["orientation"] = (c * c) * (a * b).bar()
    return tests


def predict(terms, values, target):
    """Solve a discovered equation linear in a missing output, with outward rounding."""
    coeff = [None, None]
    for factor, keys in terms:
        exponent = keys.count(target)
        if exponent > 1:
            return None
        t = constant(factor if exponent else -factor)
        for k in keys:
            if k != target:
                t = t * Node("input", (k,), values[k])
        coeff[exponent] = coeff[exponent] + t if coeff[exponent] else t
    if not coeff[1]:
        return None
    lhs, rhs = coeff[1], coeff[0] or constant(0)
    a, b = lhs.value, rhs.value
    m = a.length(False)
    if m <= a.radius:
        return None
    p = Disk((a.re * b.re + a.im * b.im) / a.squared, (a.re * b.im - a.im * b.re) / a.squared)
    radius = (b.radius + a.radius * p.length(True)) / (m - a.radius)
    return lhs, rhs, Disk(p.re, p.im, radius)


def frequencies(raw, resolution):
    check(isinstance(raw, list) and len(raw) == 2)
    a, b = map(number, raw)
    step = number(resolution)
    check(0 < a < b and step >= 0)
    lines = {"a": 2 * a, "b": 2 * b, "c": a + b, "difference": b - a}
    collision = b == 3 * a
    # Also guard against overlap with the constant term.
    unique = sorted({Q(0), *lines.values()})
    separation = min(v - u for u, v in pairwise(unique))
    return {
        "frequencies": {k: str(z) for k, z in lines.items()},
        "separation": str(separation),
        "overlap": collision,
        "resolved": separation >= step,
    }


def analyze(raw, layout, terms):
    check(isinstance(raw, dict) and raw.keys() <= set(NAMES))
    data = {k: Disk.read(v) for k, v in raw.items()}
    missing = sorted(set(NAMES) - raw.keys())
    out = {"status": "forecast" if missing else "unresolved", "missing": missing}
    if not layout["resolved"]:
        return out | {"reason": "insufficient_resolution"}
    alias = layout["overlap"]
    if missing:
        if len(missing) == 1 and not alias:
            guess = predict(terms, data, missing[0])
            if guess is not None:
                out["prediction"] = {missing[0]: guess[-1].record()}
            else:
                out["reason"] = "singular_prediction"
        return out
    from .alignment_inverse import recover

    ball = condition(data, alias).value
    conflicts = {}
    for key, test in phases(data, alias).items():
        z = test.value
        if abs(z.im) > z.radius or (key == "orientation" and z.re > z.radius):
            conflicts[key] = z.record()
    if conflicts:
        out["phase_failure"] = conflicts
    failure = ball.away() or bool(conflicts)
    if failure:
        status = "refuted"
    else:
        values = [data[k] for k in NAMES]
        exact = all(not z.radius for z in values)
        witness = recover(values, alias) if not ball.re and not ball.im else None
        if witness:
            status = "possible"
            out["realization"] = witness
        elif exact:
            status = "refuted"
            out["reason"] = "no_real_modes"
        else:
            status = "unresolved"
    return out | {
        "residual": ball.record(),
        "test": "resonance" if alias else "cubic",
        "status": status,
    }
