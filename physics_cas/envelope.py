"""Global separation of exponential columns, including the two infinite tails."""

from dataclasses import dataclass
from functools import lru_cache

import sympy as sp

from .layered import decay
from .validated import ONE, ZERO, Interval, Unresolved
from .yukawa import _absolute, point, render


@dataclass(frozen=True)
class Envelope:
    weights: tuple
    pivots: tuple
    intervals: list
    bound: Interval | None
    violation: sp.Rational | None
    fixed: tuple = ()


def _project(times, raw, mass, free):
    """Enforce sum A = 0 and, for a free line, q(M) = q'(M) = 0 exactly.

    The returned intervals enclose coefficients *defined* by the indicated
    three equations. Individual rounded endpoints need not obey them.
    """
    a = [point(x) for x in raw]
    active = [i for i in range(1, len(a)) if raw[i]]
    if not free or not active:
        a[0] = -sum(a[1:], ZERO)
        return a, (0,)
    if len(active) < 2:
        raise Unresolved("Недостаточно коэффициентов для двойного корня")
    j, k = active[0], active[-1]
    drops = [ONE + -decay(mass * t) for t in times]
    slopes = [point(t) * decay(mass * t) for t in times]
    det = drops[j] * slopes[k] + -(drops[k] * slopes[j])
    inv = det.inverse()
    a[j] = a[k] = ZERO
    x = -sum((v * r for v, r in zip(a, drops, strict=True)), ZERO)
    y = -sum((v * r for v, r in zip(a, slopes, strict=True)), ZERO)
    a[j] = (x * slopes[k] + -(y * drops[k])) * inv
    a[k] = (y * drops[j] + -(x * slopes[j])) * inv
    a[0] = -sum(a[1:], ZERO)
    return a, (0, j, k)


def _cover(times, coeff, mass, low, high, free, target, budget, support):
    """Enclose q(m) - target(m) pointwise on the positive real axis.

    On finite segments use direct bounds, slopes, or one sign of curvature.
    A genuine negative sample generates a new column. An inconclusive interval
    never allows a model to be rejected.
    """
    proof = []
    # Combine equal exponents before enclosure, including the target itself.
    terms = [(t, v) for t, v in zip(times, coeff, strict=True) if v != ZERO or t in (0, times[-1])]

    @lru_cache(maxsize=1024)
    def values(rate):
        return tuple(decay(t * rate) for t, _ in terms)

    def evaluate(a, b, order, off):
        if a == b and ((a == 0 and order == 0) or (free and a == mass and not off and order <= 1)):
            return ZERO
        left = values(a)
        right = values(b) if b is not None else [ONE if not t else ZERO for t, _ in terms]
        total = ZERO
        for (t, v), x, y in zip(terms, left, right, strict=True):
            if off and target:
                if not t:
                    v += -ONE
                elif t == times[-1]:
                    v += ONE
            total += v * point((-t) ** order) * x.hull(y)
        return total

    def check(a, b, off):
        f = evaluate(a, b, 0, off)
        if f.lo >= 0:
            return "range"
        if b is None:
            return None
        if evaluate(a, a, 0, off).lo < 0 or evaluate(b, b, 0, off).lo < 0:
            return None
        slope = evaluate(a, b, 1, off)
        if slope.lo >= 0 or slope.hi <= 0:
            return "increasing" if slope.lo >= 0 else "decreasing"
        second = evaluate(a, b, 2, off)
        if second.hi <= 0:
            return "concave"
        if second.lo >= 0:
            if evaluate(a, a, 1, off).lo >= 0:
                return "convex_up"
            if evaluate(b, b, 1, off).hi <= 0:
                return "convex_down"
        return None

    # At either window edge prove both conditions on the adjacent closed
    # pieces. Mass zero is included by continuity, never used as a finite mode.
    start, end = support or (sp.S.Zero, None)
    pending = [
        (a, b, off, 0)
        for a, b, off in (
            (start, low, True),
            (low, mass, False),
            (mass, high, False),
            (high, end, True),
        )
    ]
    for _ in range(budget):
        if not pending:
            return proof, None
        a, b, off, depth = pending.pop()
        if reason := check(a, b, off):
            proof.append([str(a), str(b) if b is not None else None, reason])
            continue
        if depth >= 70:
            raise Unresolved("Нет проверки знака на интервале")
        m = 2 * a if b is None else (a + b) / 2
        if evaluate(m, m, 0, off).hi < 0:
            return [], m
        pending.extend([(m, b, off, depth + 1), (a, m, off, depth + 1)])
    raise Unresolved("Исчерпан бюджет разбиения")


def certify(problem, raw, cap, target, slack):
    """Account for correlated profiles once, after forming the contrast."""
    times, mass = problem.times, problem.mass
    scaled = [v * (1 + slack) for v in raw]
    if cap is not None:
        # Nonnegative floor slack*(1-exp(-d*m)), paid for at the capped line.
        scaled[0] += slack
        scaled[-1] -= slack
    a, pivots = _project(times, scaled, mass, cap is None)
    intervals, violation = _cover(
        times, a, mass, problem.low, problem.high, cap is None, target, 4096, problem.support
    )
    if violation is not None:
        return Envelope(tuple(a), pivots, [], None, violation)
    bound = ZERO
    for v, (_, y, e) in zip(a, problem.rows, strict=True):
        bound += v * point(y - problem.rows[0][1]) + _absolute(v) * point(e)
    for profile in problem.profiles:
        bound += _absolute(sum((v * point(t) for v, t in zip(a, profile, strict=True)), ZERO))
    if cap is not None:
        line = sum((v * decay(mass * t) for v, t in zip(a, times, strict=True)), ZERO)
        bound += point(cap) * Interval(max(0, line.lo), max(0, line.hi))
    return Envelope(
        tuple(a),
        pivots,
        intervals,
        bound,
        None,
        tuple(None if i in pivots else str(v) for i, v in enumerate(scaled)),
    )


def evidence(cert):
    return {
        "pivots": list(cert.pivots),
        "fixed": list(cert.fixed),
        "weights": list(map(render, cert.weights)),
        "cover": cert.intervals,
        "budget": render(cert.bound),
    }
