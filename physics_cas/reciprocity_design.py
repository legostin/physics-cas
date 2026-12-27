"""Certify that a sufficient set of probes has minimum cardinality for the same bound."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

from .coherence_rank import pivots
from .contrast import dot
from .reciprocity_rows import at, check


def inspect(p, k, answer, required):
    """A smaller design would have to keep the optimum already at this parameter point.

    It suffices to test subsets of *saturated* inequalities. If those can all
    be fitted with zero residual, a small convex move toward that fit improves
    every one of them while keeping the strict inequalities strict.
    """
    t, v, upper = map(Q, (answer["calibration"], answer["weight"], answer["upper"]))
    matrix = list(map(Q, answer["nuisance"]))
    active = {}
    for z in p.probes:
        y0, y1 = (at(r, t) for r in z.residuals(p.targets[k]))
        y = y0 + v * (y1 - y0)
        row = tuple(at(r, t) for r in z.columns)
        cost = abs(y - dot(row, matrix)) / z.width
        check(cost <= upper)
        if cost == upper:
            active[z.name] = (*row, y)
    report = {"saturated": list(active), "sufficient": len(required), "minimal": None}
    if not upper or not required:
        return report
    size = min(len(active), len(required) - 1)
    if comb(len(active), size) > 1000:
        return report
    counts = Counter()
    for keys in combinations(active, size):
        if not keys:
            counts["0"] += 1
            continue
        A = sp.Matrix([active[name] for name in keys])
        rank = len(pivots(A[:, :-1]))
        if len(pivots(A)) != rank:
            return report
        counts[str(rank)] += 1
    check(len(active) >= len(required))
    return report | {
        "minimal": len(required),
        "tested": sum(counts.values()),
        "rank_counts": dict(counts),
    }
