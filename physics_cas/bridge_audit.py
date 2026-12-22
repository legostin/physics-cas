"""Independent endpoint count and optimum, without materializing joint maps."""

from fractions import Fraction as Q
from itertools import groupby
from math import prod

from .bridge_models import Map, check, maps, read, structures
from .bridge_predict import report
from .bridge_search import Fit, Law
from .lab import encode


def direct(domain, mapping, k, a):
    ratios = []
    for row in domain.train:
        total = Q(0)
        for sign, powers in mapping.terms:
            num, den = Q(sign), Q(1)
            for u, n in zip(row.values, powers, strict=True):
                if n > 0:
                    num *= u**n
                elif n < 0:
                    den *= u ** (-n)
            if den == 0:
                return "pole"
            total += num / den
        if mapping.reciprocal and not total:
            return "pole"
        coord = [x**a for x in row.axis]
        kernel = coord[0] if len(coord) == 1 else coord[0] - coord[1]
        y, z = row.y
        if not kernel or not total:
            if y:
                return "sign"
            continue
        scale = total / kernel if mapping.reciprocal else 1 / (total * kernel)
        if scale * y <= 0:
            return "sign"
        low, high = sorted(abs(v) ** k * abs(scale) for v in (y, z))
        ratios.append((low, high, row.name))
    l = max(ratios, key=lambda v: v[0])
    h = min(ratios, key=lambda v: v[1])
    return Fit(mapping, l[0], h[1], l[2], h[2])


def reverse(groups, e):
    """Start from the largest upper endpoint and decrease the threshold.
    Count admissible tuples once when passing their smallest upper endpoint.
    """
    ends = []
    events = []
    for i, g in enumerate(groups):
        for f in g:
            ends.append((f.high, i, f.low))
            l, h = (1 - e) * f.low, (1 + e) * f.high
            if l <= h:
                events.extend([(h, 1, i), (l, 0, i)])
    best = Q(1)
    minima = {}
    for h, block in groupby(sorted(ends, reverse=True), key=lambda v: v[0]):
        for _, i, l in block:
            minima[i] = min(minima.get(i, l), l)
        if len(minima) == len(groups):
            largest = max(minima.values())
            best = min(best, 1 - 2 * h / (largest + h))
    active = [0] * len(groups)
    count = 0
    for _, start, i in sorted(events, reverse=True):
        if start:
            count += prod(active[:i] + active[i + 1 :])
            active[i] += 1
        else:
            active[i] -= 1
    return max(Q(0), best), count


def audit(raw):
    p = read(raw["input"])
    counts = {
        "structures": 0,
        "maps": 0,
        "combinations": 0,
        "sign": 0,
        "pole": 0,
        "symmetry": 0,
        "finite": 0,
    }
    by_key = {}
    for item in raw["laws"] or ([raw["best"]] if raw["best"] else []):
        by_key.setdefault((item["power"], item["exponent"], tuple(item["map_unit"])), []).append(
            item
        )
    profile = []
    candidates = []
    optimum = None
    n = 0
    for k, a, dim, coef, totals, cols in structures(p):
        counts["structures"] += 1
        counts["combinations"] += prod(totals)
        groups = []
        for d, c in zip(p.domains, cols, strict=True):
            results = {}
            for m in maps(c, dim, p.terms):
                counts["maps"] += 1
                if any(not m.symmetric(i, j) for i, j in d.exchanges):
                    counts["symmetry"] += 1
                    continue
                fit = direct(d, m, k, a)
                if isinstance(fit, str):
                    counts[fit] += 1
                else:
                    results[m] = fit
            groups.append(results)
        if not all(groups):
            continue
        counts["finite"] += prod(map(len, groups))
        value, count = reverse([g.values() for g in groups], p.tolerance)
        n += count
        profile.append([k, a, list(dim), list(map(len, groups)), str(value), count])
        optimum = value if optimum is None else min(optimum, value)
        for item in by_key.get((k, a, dim), []):
            fits = []
            for d, g in zip(p.domains, groups, strict=True):
                m = item["maps"][d.name]
                mapping = Map(
                    tuple((sign, tuple(indices)) for sign, *indices in m["terms"]), m["reciprocal"]
                )
                check(mapping in g)
                fits.append(g[mapping])
            candidates.append(Law(k, a, dim, coef, tuple(fits)))
    candidates.sort(key=lambda l: l.key)
    check(n == len(raw["laws"]) and len(set(candidates)) == len(candidates))
    best = candidates[0] if candidates else None
    check((best.loss if best else None) == optimum)
    if n:
        check(len(candidates) == n and all(l.loss <= p.tolerance for l in candidates))
    rebuilt = report(raw["input"], p, counts, profile, candidates if n else [], best, saved=raw)
    check(encode(rebuilt) == encode(raw), "Не подтверждены формулы или границы")
    return raw
