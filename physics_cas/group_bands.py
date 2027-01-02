"""Exact common additive error for grouped readings with optional fixed values.

A lower bound uses one pinned reading or two readings in the same group.
A feasible assignment at that tolerance supplies the other direction.
"""

from collections import defaultdict
from fractions import Fraction as Q

from .copy_algebra import check


def solve(keys, intervals, fixed):
    check(len(keys) == len(intervals) and all(lo <= hi for lo, hi in intervals))
    groups = defaultdict(list)
    for i, k in enumerate(keys):
        groups[k].append(i)
    ends = {}
    radius, support = Q(0), []
    for k, ids in groups.items():
        left = max(ids, key=lambda i: intervals[i][0])
        right = min(ids, key=lambda i: intervals[i][1])
        lo, hi = intervals[left][0], intervals[right][1]
        ends[k] = lo, hi
        if k in fixed:
            gaps = [(lo - fixed[k], [left]), (fixed[k] - hi, [right])]
        else:
            gaps = [((lo - hi) / Q(2), [left, right])]
        for d, claim in gaps:
            if d > radius:
                radius, support = d, claim
    centers = {k: fixed.get(k, (lo + hi) / Q(2)) for k, (lo, hi) in ends.items()}
    return {
        "radius": str(radius),
        "support": support,
        "values": [str(centers[k]) for k in keys],
    }


def exact(x):
    check(type(x) is str)
    q = Q(x)
    check(x == str(q))
    return q


def certify(keys, intervals, fixed, proof):
    """Check both sides directly, without sorting or optimizing again."""
    check(len(keys) == len(intervals) and all(lo <= hi for lo, hi in intervals))
    check(type(proof) is dict and proof.keys() == {"radius", "support", "values"})
    d = exact(proof["radius"])
    claim = proof["support"]
    values = proof["values"]
    check(type(claim) is list and all(type(i) is int and 0 <= i < len(keys) for i in claim))
    check(d >= 0 and type(values) is list and len(values) == len(keys))
    check((d == 0 and not claim) or (d > 0 and len(claim) in (1, 2)))
    if len(claim) == 1:
        i = claim[0]
        k = keys[i]
        check(k in fixed)
        a, b = intervals[i]
        check(d == max(a - fixed[k], fixed[k] - b))
    elif claim:
        i, j = claim
        check(keys[i] == keys[j] and 2 * d == intervals[i][0] - intervals[j][1])
    answer = fixed.copy()
    for k, (lo, hi), val in zip(keys, intervals, values, strict=True):
        x = exact(val)
        check(lo <= hi and lo - d <= x <= hi + d and answer.setdefault(k, x) == x)
    return d
