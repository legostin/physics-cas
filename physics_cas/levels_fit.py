"""Exact homogeneous projections with open faces, conflict certificates and error budgets."""

from fractions import Fraction as Q

from .coherence_fit import project, solve
from .latent_lp import add_eq, negate, vector
from .levels_models import check


def faces(p, bands):
    return [row for k, v in bands.items() for row in p.forms[k].sides(*v)]


def check_values(p, bands, point):
    check(min(point) > 0)
    check(all(lo <= p.forms[k].value(point) <= hi for k, (lo, hi) in bands.items()))


def test(p, bands, proof=None):
    # All data are ratios. A strictly positive solution can always be rescaled
    # to place its smallest component at or above 1, even on a boundary.
    rows = faces(p, bands)
    rows.extend((negate(a), Q(-1)) for a in p.axes.values())
    result = solve(rows, (Q(0),) * len(p.states), proof)
    if "point" in result:
        check_values(p, bands, vector(result, "point"))
    return result


def ranges(p, bands, proof):
    rows = faces(p, bands)
    axes = p.axes
    rows.extend((negate(a), Q(0)) for a in axes.values())
    out = {}
    for key in p.targets:
        joint = rows.copy()
        f = p.forms[key]
        add_eq(joint, f.bottom, Q(1))
        sol = project(joint, axes, f.top, proof)
        iv = sol["interval"]
        for j, item in enumerate(sol["bounds"]):
            if not iv["closed"][j]:
                continue
            x = vector(item["margin"], "point")[:-1] if "margin" in item else vector(item, "point")
            check_values(p, bands, x)
            check(f.value(x) == Q(iv["ends"][j]))
        out[key] = sol
    return out


def widen(bands, t):
    return {
        k: ((a + b - (b - a) * t) / 2, (a + b + (b - a) * t) / 2) for k, (a, b) in bands.items()
    }


def tolerance(p, bands, proof):
    """Enclose the infimum of a common width factor. Zero-width data stay exact."""
    fixed = {k: v for k, v in bands.items() if v[0] == v[1]}
    seed = test(p, fixed)
    if "conflict" in seed:
        return {"status": "impossible", "fixed": list(fixed), "evidence": test(p, fixed, proof)}
    center = widen(bands, Q(0))
    if "point" in test(p, center):
        return {"status": "centers", "factor": "0", "evidence": test(p, center, proof)}
    lo, hi = Q(0), Q(1)
    if "point" not in test(p, bands):
        # Any model fitting the exact readings gives a finite feasible ceiling.
        x = vector(seed, "point")
        hi = max(
            abs(2 * p.forms[k].value(x) - a - b) / (b - a) for k, (a, b) in bands.items() if b > a
        )
        check(hi > 1)
        # A remote seed might be a poor bound. Bracket the threshold
        # within a factor of two before the user-selected binary refinements.
        hi = Q(2) ** (hi.numerator.bit_length() - hi.denominator.bit_length() + 1)
        a, b = 0, hi.numerator.bit_length() - 1
        while b > a + 1:
            m = (a + b) // 2
            if "point" in test(p, widen(bands, Q(2) ** m)):
                b = m
            else:
                a = m
        lo, hi = Q(2) ** a, Q(2) ** b
    for _ in range(p.precision):
        trial = (lo + hi) / 2
        if "point" in test(p, widen(bands, trial)):
            hi = trial
        else:
            lo = trial
    lower, upper = (test(p, widen(bands, t), proof) for t in (lo, hi))
    check("conflict" in lower and "point" in upper)
    return {
        "status": "bracket",
        "excluded": str(lo),
        "feasible": str(hi),
        "lower": lower,
        "upper": upper,
    }


def fit(p, bands, proof):
    groups = list(bands)
    witness = test(p, bands, proof)
    out = {"order": groups, "fit": witness}
    if "point" in witness:
        out["targets"] = ranges(p, bands, proof)
    else:
        # Irreducible under removal of a reading. Not necessarily of minimum size.
        core = bands.copy()
        for k in groups:
            trial = {j: b for j, b in core.items() if j != k}
            if "conflict" in test(p, trial):
                core = trial
        out["core"] = {
            "names": list(core),
            "conflict": test(p, core, proof)["conflict"],
            "without": {
                k: test(p, {j: v for j, v in core.items() if k != j}, proof)["point"] for k in core
            },
        }
    if p.precision:
        out["tolerance"] = tolerance(p, bands, proof)
    return out
