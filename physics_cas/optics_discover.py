"""Derive integer constraints on an unknown factor from observed identities."""

from fractions import Fraction as Q
from itertools import product
from math import gcd

import sympy as sp

from .contrast import Limit
from .drive_models import check
from .products import fit, power, relations


def directions(size, bound):
    # H and 1/H represent the same direction. Powers with a common divisor
    # absorb that divisor into a new positive H.
    for v in product(range(-bound, bound + 1), repeat=size):
        if gcd(*v) == 1 and next(t for t in v if t) > 0:
            yield v


def contrast(case, weights):
    lo, hi = 1, 1
    for r in case:
        w = 2 * weights.get(r.name, 0)
        a, b = r.outer
        lo *= power(a if w > 0 else b, w)
        hi *= power(b if w > 0 else a, w)
    return lo, hi


def discover(metric, free, cases, tags, bound):
    """A nonzero contrast forces a lower bound on |log H|. Tiny contrasts
    then give *exact* homogeneous equations on bounded integer exponents.
    """
    identities = relations(metric.rows(cases[0]))
    viable = [i for i, c in enumerate(cases) if "point" in fit(free.rows(c))]
    if not viable:
        return {
            "variables": list(tags),
            "directions": 0,
            "viable": [],
            "rules": [],
            "eliminated": [],
            "candidates": {},
        }
    rows = free.rows(cases[0])
    rules = []
    for weights in identities:
        exponents = [
            2 * sum(weights.get(r.name, 0) * r.row[j] for r in rows)
            for j in range(len(free.variables))
        ]
        check(all(x.denominator == 1 for x in exponents))
        coeff = {name: int(x) for name, x in zip(free.variables, exponents, strict=True) if x}
        # Independent factor amplitudes in different states cannot be
        # compared as if the same logarithm occurred in every row.
        active = {k.split(".")[0] for k in coeff}
        if len(active) != 1:
            continue
        state = next(iter(active))
        vector = [coeff.get(state + ".F" + t, 0) for t in tags]
        check(len(coeff) == sum(v != 0 for v in vector))
        spans = [contrast(cases[i], weights) for i in viable]
        lower = min(max(a, 1 / b, 1) for a, b in spans)
        upper = max(max(b, 1 / a) for a, b in spans)
        rules.append(
            {
                "state": state,
                "weights": weights,
                "vector": vector,
                "lower": str(lower),
                "upper": str(upper),
                "limit": bound * sum(map(abs, vector)),
            }
        )
    for rule in rules:
        for j, s in enumerate(rules):
            if rule["state"] == s["state"] and power(Q(rule["upper"]), s["limit"]) < Q(s["lower"]):
                rule["zero_by"] = j
                break
    counts = [0] * len(rules)
    n = 0
    answers = {}
    tests = [(i, r["vector"], Q(r["lower"]) > 1, "zero_by" in r) for i, r in enumerate(rules)]
    for direction in directions(len(tags), bound):
        n += 1
        for i, vector, nonzero, zero in tests:
            val = sum(x * y for x, y in zip(direction, vector, strict=True))
            if (not val and nonzero) or (val and zero):
                counts[i] += 1
                break
        else:
            answers["law" + str(len(answers))] = {
                tag: v for tag, v in zip(tags, direction, strict=True) if v
            }
    return {
        "variables": list(tags),
        "directions": n,
        "viable": viable,
        "rules": rules,
        "eliminated": counts,
        "candidates": answers,
    }


def extend(result, states, cases, build):
    """Prove rigidity beyond the enumerated box, then seek an adjacent rival.
    A successful rival at K+1 makes the K certificate sharp. Missing one
    leaves a lower bound, regardless of the number of neighbours tested.
    """
    rules = result["rules"]
    if len(result["candidates"]) != 1 or not any(Q(r["lower"]) > 1 for r in rules):
        return
    tags = result["variables"]
    driver = next(iter(result["candidates"].values()))
    ray = tuple(driver.get(t, 0) for t in tags)

    def constraints(k):
        basis = []
        refs = []
        for i, r in enumerate(rules):
            for j, s in enumerate(rules):
                if r["state"] != s["state"] or Q(s["lower"]) <= 1:
                    continue
                degree = k * sum(map(abs, s["vector"]))
                try:
                    strict = power(Q(r["upper"]), degree) < Q(s["lower"])
                except Limit:
                    continue
                if strict:
                    basis.append(r["vector"])
                    refs.append([i, j, degree])
                    break
        if (
            basis
            and sp.Matrix(basis).rank() == len(tags) - 1
            and sp.Matrix(basis) * sp.Matrix(ray) == sp.zeros(len(basis), 1)
        ):
            return refs

    a, b = 0, 257
    while b - a > 1:
        mid = (a + b) // 2
        if constraints(mid):
            a = mid
        else:
            b = mid
    if not a or a < max(map(abs, ray)):
        return
    ext = result["rigidity"] = {"through": a, "forced": constraints(a), "ray": list(ray)}
    if a == 256:
        return
    for i in reversed(range(len(tags))):
        for sign in (-1, 1):
            d = tuple(b * v + sign * int(i == j) for j, v in enumerate(ray))
            if max(map(abs, d)) != b or gcd(*d) != 1:
                continue
            raw = dict(zip(tags, d, strict=True))
            m = build(states, ("rival",), {"rival": raw}, [])
            for j in result["viable"]:
                if any(r.inner is None for r in cases[j]):
                    continue
                try:
                    trial = fit(m.rows(cases[j], True))
                except Limit:
                    continue
                if "point" in trial:
                    ext["rival"] = {
                        "exponents": raw,
                        "branch": j,
                        "variables": m.variables,
                        "point": trial["point"],
                    }
                    return
