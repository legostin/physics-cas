"""One-sided tests of the initial slope without a finite expansion in basis functions."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

from .bridge_models import num
from .expressions import symbols
from .resilient_models import TRUST, check, natural
from .transport_moments import log_bounds
from .yukawa import exponential


@dataclass(frozen=True)
class Knot:
    name: str
    group: str
    t: tuple
    lo: Q
    hi: Q
    phi: tuple = ()


def transformed(knot, k):
    a, b = knot.t

    def phi(x, idx):
        if not k:
            return x * x
        return Q(exponential(sp.Rational(k * x)).rational()[idx]) - 1 - k * x

    return Knot(knot.name, knot.group, knot.t, knot.lo, knot.hi, (max(Q(0), phi(a, 0)), phi(b, 1)))


def chord(i, j, h):
    # Concavity in phi of R(t) - m*t, m=R'(0).
    if not (i.phi[1] < j.phi[0] and j.phi[1] < h.phi[0]):
        return None
    l = (j.phi[0] - i.phi[1]) / (h.phi[1] - i.phi[1])
    r = (j.phi[1] - i.phi[0]) / (h.phi[0] - i.phi[0])
    gap = max(j.hi - i.lo - s * (h.lo - i.lo) for s in (l, r))
    delta = j.t[1] - (1 - l) * i.t[0] - l * h.t[0]
    if gap >= 0 or delta <= 0:
        return None
    return {
        "triple": [i.name, j.name, h.name],
        "fraction": [str(l), str(r)],
        "gap": str(gap),
        "time": str(delta),
        "slope": str(gap / delta),
    }


def flat(knots):
    """Try R(t)=a+b*phi(t), with a positive and b nonnegative, rounding inward."""
    if not knots:
        return {"a": "1", "b": "0", "values": {}}
    low, high = Q(0), None
    for j in knots:
        for l, u in [(Q(0), Q(0))] + [(i.lo, i.phi[0]) for i in knots]:
            # l - b*u <= a <= j.hi - b*j.phi[1]
            c = j.phi[1] - u
            rhs = j.hi - l
            if c > 0:
                high = rhs / c if high is None else min(high, rhs / c)
            elif c < 0:
                low = max(low, rhs / c)
            elif rhs < 0:
                return None
    if high is not None and high < low:
        return None
    b = low if high is None else (low + high) / 2
    lo = max([Q(0)] + [i.lo - b * i.phi[0] for i in knots])
    hi = min(j.hi - b * j.phi[1] for j in knots)
    if hi < lo or hi <= 0:
        return None
    a = (lo + hi) / 2
    values = {}
    for row in knots:
        l, r = [a + b * v for v in row.phi]
        check(row.lo <= l <= r <= row.hi)
        values[row.name] = [str(l), str(r)]
    return {"a": str(a), "b": str(b), "values": values}


def test(rows, masks, k):
    check(0 <= k <= 16)
    knots = [transformed(i, k) for i in rows]
    proofs = []
    incomplete = False
    cuts = [
        ({x.group for x in three}, c) for three in combinations(knots, 3) if (c := chord(*three))
    ]
    cuts.sort(key=lambda pair: Q(pair[1]["slope"]))
    for mask in masks:
        use = [i for i in knots if i.group not in mask]
        proof = next((c for g, c in cuts if g.isdisjoint(mask)), None)
        if proof:
            m = Q(proof["slope"])
            val, key = min((m / (x.hi - m * x.t[1]), x.name) for x in use)
            proofs.append(proof | {"ignored": list(mask), "tangent": key, "relative": str(val)})
        elif f := flat(use):
            return {"growth": str(k), "status": "witness", "ignored": list(mask), **f}
        else:
            incomplete = True
    if incomplete:
        return {"growth": str(k), "status": "unresolved"}
    return {
        "growth": str(k),
        "status": "negative",
        "proof": proofs,
        "slope": str(max(Q(c["slope"]) for c in proofs)),
        "relative": str(max(Q(c["relative"]) for c in proofs)),
    }


def study(spec):
    check(
        {"curve", "growth", "faults"}
        <= set(spec)
        <= {"curve", "growth", "faults", "bracket", "digits"}
    )
    raw = spec["curve"]
    check(isinstance(raw, list) and 1 <= len(raw) <= 32)
    knots = []
    for row in raw:
        check(isinstance(row, list) and len(row) == 5)
        name, group, x, l, h = row
        x, l, h = map(num, (x, l, h))
        check(1 <= x <= 16 and 0 < l <= h)
        if group != TRUST:
            symbols([group])
        knots.append(Knot(name, group, log_bounds(x), l, h))
    symbols([v.name for v in knots])
    knots.sort(key=lambda v: v.t)
    gs = sorted({v.group for v in knots} - {TRUST})
    b = min(natural(spec["faults"], 0, 5), len(gs))
    check(comb(len(gs), b) <= 4096)
    masks = list(combinations(gs, b))

    def evaluate(k):
        return test(knots, masks, k)

    report = evaluate(num(spec["growth"]))
    if "bracket" not in spec:
        check("digits" not in spec)
        return report
    bracket = spec["bracket"]
    check(isinstance(bracket, list) and len(bracket) == 2)
    unit = 10 ** natural(spec.get("digits", 8), 0, 12)
    a, b = (unit * num(s) for s in bracket)
    check(a.denominator == b.denominator == 1 and 0 <= a < b <= 16 * unit)
    lo, hi = int(a), int(b)
    below, above = evaluate(a / unit), evaluate(b / unit)
    if below["status"] != "negative" or above["status"] != "witness":
        return report | {"boundary": {"status": "unresolved", "ends": [below, above]}}
    while hi - lo > 1:
        mid = (lo + hi) // 2
        v = evaluate(Q(mid, unit))
        if v["status"] == "negative":
            below, lo = v, mid
        elif v["status"] == "witness":
            above, hi = v, mid
        else:
            break
    return report | {
        "boundary": {
            "status": "bracketed" if hi - lo == 1 else "partial",
            "lower": below,
            "upper": above,
        }
    }
