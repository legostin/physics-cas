"""Find cancellations and design a test using two sources in the quadratic model."""

from bisect import bisect_left
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product

from .mirror_models import check, choices, label


def signed_floor(pair):
    a, b = pair
    if a * b <= 0:
        return Q(0)
    return min(abs(a), abs(b))


def difference(left, right):
    return tuple(a - b for a, b in zip(left, right, strict=True))


def optimal(rows, lower):
    """Bound max |q_i t + a_i|/cost_i for all |t| ≥ lower, including
    affine uncertainty in the q's driven by the very same parameter.
    """
    plans = {}
    for k, (q, a, cost) in rows.items():
        check(len(q) == 2 and cost > 0)
        plans[(k,)] = max(Q(0), (lower * signed_floor(q) - abs(a)) / cost)
    for i, j in combinations(rows, 2):
        q, a, c = rows[i]
        r, b, d = rows[j]
        det = [x * b - y * a for x, y in zip(q, r, strict=True)]
        if not signed_floor(det):
            continue
        # The numerator has fixed sign. The denominator is convex, so the
        # inequality between the two endpoint values extends to the interval.
        plans[(i, j)] = min(
            abs(z) / (abs(x) * d + abs(y) * c) for z, x, y in zip(det, q, r, strict=True)
        )
    return {
        n: max(((v, k) for k, v in plans.items() if len(k) <= n), default=(Q(0), ()))
        for n in (1, 2)
    }


def plan(charges, sources, channels, d_min, e_max):
    """Each measurement bounds |eta| with an individual cost scale.
    Each source has a menu of pairs. Use one or two pairs per source.
    """
    check(d_min > 0 and e_max > 0 and len(sources) == 2 and len(set(sources)) == 2)
    for q, r, a in charges.values():
        check(all(isinstance(x, Q) for x in (q, r, a)))
    s, t = sources
    dq1, dq2, da = difference(charges[s], charges[t])
    gap = max(Q(0), d_min * signed_floor((dq1, dq2)) - e_max * abs(da))
    options = {}
    for src in sources:
        rows = {}
        for name, (a, b, cost) in channels[src].items():
            x, y, z = difference(charges[a], charges[b])
            rows[name] = ((x, y), z, cost)
        options[src] = optimal(rows, d_min / e_max)
    result = {}
    for n, m in product((1, 2), repeat=2):
        p, c = options[s][n]
        q, d = options[t][m]
        bound = 2 * gap * p * q / (p + q) if p and q else Q(0)
        for budget in range(n + m, 5):
            key = str(budget)
            if key not in result or Q(result[key]["lower"]) < bound:
                result[key] = {
                    "lower": str(bound),
                    "pairs": {s: list(c), t: list(d)},
                    "margins": {s: str(p), t: str(q)},
                }
    return {"source_gap": str(gap), "budgets": result}


def placements(rules, weak):
    g = choices(rules)
    active = sorted(k for k in g if k)
    electroweak = {}
    for y, l in product(active, repeat=2):
        u = (1 - weak) * y + weak * l
        if u:
            electroweak.setdefault(u, (y, l))
    return g, active, electroweak


def tune(weights, cap, weak=Q("0.23"), K=(Q(5), Q(7))):
    """For each row (QCD, EM, universal) find an explicit zero at fixed
    weak mixing. Search the entire interval in K by inverting the slope.
    """
    check(1 <= cap <= 6 and 0 <= weak <= 1 and 0 < K[0] <= K[1])
    found = {}
    for n in range(1, cap + 1):
        for rules in combinations_with_replacement([-1, 0, 1], n):
            v = -sum(rules)
            if not v:
                continue
            groups, active, ew = placements(rules, weak)
            allowed = sorted(ew)
            for key, (q, a, b) in weights.items():
                if key in found:
                    continue
                check(all(isinstance(x, Q) for x in (q, a, b)) and q and a)
                for c in active:
                    lo, hi = sorted((-v * b - k * c * q) / a for k in K)
                    j = bisect_left(allowed, lo)
                    if j == len(allowed) or allowed[j] > hi:
                        continue
                    u = allowed[j]
                    y, l = ew[u]
                    k = -(v * b + u * a) / (c * q)
                    check(k * c * q + u * a + v * b == 0 and K[0] <= k <= K[1])
                    found[key] = {
                        "id": label((n, 2 * v, y, l, c)),
                        "size": n,
                        "K": str(k),
                        "H": str(u),
                        "tracks": list(rules),
                        "wrapping": [list(groups[t][0]) for t in (y, l, c)],
                    }
                    break
    return found
