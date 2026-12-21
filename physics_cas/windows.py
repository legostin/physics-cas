"""Exact one-dimensional design of bounded-error discrimination experiments."""

from dataclasses import dataclass
from itertools import combinations
from math import comb

import sympy as sp

from .slices import isolate


@dataclass(frozen=True)
class Choice:
    setting: str
    probe: str
    point: object
    pairs: tuple


def minimum_cover(options):
    """One independently chosen position per measurement. Equal costs."""
    # Keep just the first witness for an identical set of separated pairs.
    distinct = {}
    for c in options:
        if c.pairs:
            distinct.setdefault(frozenset(c.pairs), c)
    plans = {frozenset(): ()}
    for pairs, c in distinct.items():
        for key, path in list(plans.items()):
            union = key | pairs
            if union not in plans or len(plans[union]) > len(path) + 1:
                plans[union] = path + (c,)
    all_pairs = frozenset().union(*distinct)
    return all_pairs, plans[all_pairs]


def domain(profiles):
    positive, nonzero = {}, {}
    for label, p in profiles.items():
        for prefix, constraints, collection in (
            ("positive", p.positive, positive),
            ("nonzero", p.nonzero, nonzero),
        ):
            for key, value in constraints.items():
                if value not in collection.values():
                    collection[prefix + "/" + label + "/" + key] = value
    return positive, nonzero


def arrangement(label, profiles, axis, bounds, errors):
    """Strict separations persist on open cells. No isolated point can add a pair."""
    positive, nonzero = domain(profiles)
    expressions = positive | nonzero
    gaps = {}
    active = {} if any(g == 0 for g in positive.values()) else errors
    for probe, error in active.items():
        for a, b in combinations(profiles, 2):
            delta = profiles[a].signals[probe] - profiles[b].signals[probe]
            name = f"gap/{probe}/{a}/{b}"
            expressions[name] = sp.cancel(delta**2 - (2 * error) ** 2)
            gaps[probe, a, b] = name
    events, segments = isolate(axis, expressions, *bounds)
    options, cells = [], []
    for segment in segments:
        signs = segment["signs"]
        if any(signs[k] != 1 for k in positive) or any(not signs[k] for k in nonzero):
            continue
        i = segment["after_events"]
        lo = sp.Rational(events[i - 1]["interval"][1]) if i else bounds[0]
        hi = sp.Rational(events[i]["interval"][0]) if i < len(events) else bounds[1]
        if lo >= hi:
            # A non-rational root may have a bounding box touching an endpoint.
            # Find an interior rational witness without rounding that root.
            mid = sp.Rational(segment["sample"])
            for k in range(1, 257):
                step = (bounds[1] - bounds[0]) / 2**k
                point = mid + step if mid == bounds[0] else mid - step
                if not bounds[0] < point < bounds[1]:
                    continue
                nearby, _ = isolate(axis, expressions, min(mid, point), max(mid, point))
                if not nearby:
                    break
            else:
                raise ArithmeticError("Не удалось получить внутреннюю точку")
        else:
            point = (lo + hi) / 2
            # Prefer a small rational strictly inside the certified gap.
            for n in (1, 2, 4, 8, 16, 32, 64):
                p = point.limit_denominator(n)
                if lo < p < hi:
                    point = p
                    break
        pairs = {}
        for probe in errors:
            found = tuple(
                (a, b) for (key, a, b), name in gaps.items() if key == probe and signs[name] > 0
            )
            if found:
                options.append(Choice(label, probe, point, found))
                pairs[probe] = [list(pair) for pair in found]
        cells.append({"after_events": i, "sample": str(point), "separated": pairs})
    return options, {
        "positive": {k: str(v) for k, v in positive.items()},
        "nonzero": {k: str(v) for k, v in nonzero.items()},
        "events": events,
        "accessible_cells": cells,
    }


def bernstein(poly, axis, left, right):
    """Coefficients in the degree-n Bernstein basis on the closed interval."""
    p = sp.Poly(poly, axis, domain=sp.QQ)
    if p.is_zero:
        return (sp.S.Zero,)
    n = p.degree()
    q = sp.Poly(p.as_expr().subs(axis, left + (right - left) * axis), axis)
    return tuple(
        sum(q.nth(j) * comb(k, j) / comb(n, j) for j in range(k + 1)) for k in range(n + 1)
    )


def fractions(value, axis, sample):
    num, den = sp.cancel(value).as_numer_denom()
    orientation = sp.sign(den.subs(axis, sample))
    if not orientation:
        raise ArithmeticError("Точка попала на полюс")
    return orientation * num, orientation * den


@dataclass(frozen=True)
class Bound:
    label: str
    numerator: object
    denominator: object
    above: bool
    barrier: object
    error: object


@dataclass(frozen=True)
class Window:
    choice: Choice
    interval: tuple
    guards: tuple
    bounds: tuple
    polynomials: dict

    def as_dict(self):
        c = self.choice
        return {
            "setting": c.setting,
            "probe": c.probe,
            "sample": str(c.point),
            "covers": [list(pair) for pair in c.pairs],
            "closed_interval": list(map(str, self.interval)),
            "positive_guards": list(map(str, self.guards)),
            "bounds": [
                {
                    "candidate": b.label,
                    "side": "above" if b.above else "below",
                    "threshold": str(b.barrier),
                    "error": str(b.error),
                    "numerator": str(b.numerator),
                    "denominator": str(b.denominator),
                }
                for b in self.bounds
            ],
            "bernstein": {str(p): list(map(str, v)) for p, v in self.polynomials.items()},
        }


def window(choice, profiles, axis, interval, error):
    """Shrink around one witness until all guards and independent bands are certified."""
    q = choice.point
    positive, nonzero = domain(profiles)
    guards = {}
    for expr in [*positive.values(), *nonzero.values()]:
        n, d = fractions(expr, axis, q)
        if expr in nonzero.values() and expr not in positive.values():
            n *= sp.sign(n.subs(axis, q))
        guards[n] = guards[d] = None
    values = {k: v.signals[choice.probe] for k, v in profiles.items()}
    samples = {k: value.subs(axis, q) for k, value in values.items()}
    cuts = []
    polynomials = dict(guards)
    for pair in choice.pairs:
        low, high = sorted(pair, key=samples.get)
        barrier = (samples[low] + samples[high]) / 2
        for name in (low, high):
            n, d = fractions(values[name], axis, q)
            above = name == high
            cuts.append(Bound(name, n, d, above, barrier, error))
            delta = n - barrier * d
            margin = sp.expand((delta if above else -delta) - error * d)
            polynomials[d] = polynomials[margin] = None
    if any(p.subs(axis, q) <= 0 for p in polynomials):
        raise ArithmeticError("Порог измерения не отделяет решения")
    width = min(q - interval[0], interval[1] - q)
    if width <= 0:
        raise ArithmeticError("Нужна внутренняя точка")
    for _ in range(256):
        left, right = q - width, q + width
        cert = {p: bernstein(p, axis, left, right) for p in polynomials}
        if all(min(v) > 0 for v in cert.values()):
            return Window(choice, (left, right), tuple(guards), tuple(cuts), cert)
        width /= 2
    raise ArithmeticError("Не удалось подтвердить окно измерения")
