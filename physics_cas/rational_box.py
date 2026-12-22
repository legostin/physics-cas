"""Tensor Bernstein bounds for a rational function on a closed real box."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod

import sympy as sp

from .enclose_family import Band


@lru_cache(maxsize=4096)
def axis(d, lo, hi, j):
    # Bernstein coefficients of x^j on [lo,hi] elevated to degree d.
    factors = [comb(j, t) * lo ** (j - t) * (hi - lo) ** t / Q(comb(d, t)) for t in range(j + 1)]
    return tuple(sum(comb(i, t) * a for t, a in enumerate(factors)) for i in range(d + 1))


def terms(f, variables):
    if not variables:
        return {(): Q(f)}
    return {p: Q(c) for p, c in sp.Poly(f, *variables, domain=sp.QQ).terms() if c}


@dataclass(frozen=True)
class Ratio:
    powers: tuple
    degrees: tuple

    @classmethod
    def compile(cls, top, bottom, variables):
        a, b = terms(top, variables), terms(bottom, variables)
        keys = sorted(a.keys() | b.keys())
        degrees = tuple(max((p[i] for p in keys), default=0) for i in range(len(variables)))
        if prod(d + 1 for d in degrees) > 1024:
            raise ValueError("Слишком много коэффициентов Бернштейна")
        return cls(tuple((p, a.get(p, Q(0)), b.get(p, Q(0))) for p in keys), degrees)

    def value(self, point):
        n = d = Q(0)
        for powers, a, b in self.powers:
            c = prod(x**j for x, j in zip(point, powers, strict=True))
            n += c * a
            d += c * b
        return n / d if d > 0 else None

    def controls(self, box):
        # Positive denominator controls make the quotient a convex combination
        # of control ratios. Never divide by a coefficient of unknown sign.
        size = prod(d + 1 for d in self.degrees)
        top = [Q(0)] * size
        bottom = [Q(0)] * size
        for powers, a, b in self.powers:
            axes = [
                axis(d, r.lo, r.hi, j) for d, r, j in zip(self.degrees, box, powers, strict=True)
            ]
            for i, v in enumerate(product(*axes)):
                f = prod(v)
                top[i] += f * a
                bottom[i] += f * b
        return top, bottom

    def bounds(self, box):
        top, bottom = self.controls(box)
        if min(bottom) <= 0:
            return None
        ratios = [a / b for a, b in zip(top, bottom, strict=True)]
        return Band(min(ratios), max(ratios))


def bisect(box, original):
    if not any(a.lo < a.hi for a in box):
        return None
    i = max(
        (j for j, b in enumerate(box) if b.lo < b.hi),
        key=lambda j: (box[j].hi - box[j].lo) / (original[j].hi - original[j].lo),
    )
    a = box[i]
    return i, tuple(
        box[:i] + (half,) + box[i + 1 :] for half in (Band(a.lo, a.mid), Band(a.mid, a.hi))
    )


def enclose(f, original, box, depth):
    bound = f.bounds(box)
    if bound is not None or not depth:
        return bound
    cut = bisect(box, original)
    if not cut:
        return None
    l, r = (enclose(f, original, half, depth - 1) for half in cut[1])
    return l.hull(r) if l is not None and r is not None else None
