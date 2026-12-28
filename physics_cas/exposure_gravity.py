"""Cover new minima at large relative weight and match the gravity coefficient."""

from fractions import Fraction as Q
from math import ceil, floor, gcd

from .casimir_masses import scaled, split, vacuum_matrix
from .casimir_shells import check, lower, upper
from .evolve_model import exp_box
from .exposure_regimes import nth
from .mixing_cover import TAU_LO
from .radiative_matrix import FIELD, project
from .vacuum_series import Box


def rays(row):
    """Try short directions in each stored frame. A miss leaves the case open."""
    tried = set()
    for frame in (row["basis"], FIELD):
        u, v = map(tuple, frame)
        if (u, v) in tried:
            continue
        tried.add((u, v))
        entries = {tuple(t["direction"]): t for t in row["loop"]}
        a, b, c = (entries[key] for key in (u, u + v, v))
        for x in range(7):
            for y in range(-6, 7):
                if (not x and y != 1) or gcd(x, y) != 1:
                    continue
                vec = tuple(x * i + y * j for i, j in zip(u, v, strict=True))
                terms = [(t, w) for t, w in ((a, x * x), (b, 2 * x * y), (c, y * y)) if w]
                yield vec, terms


def instability(row, t, sign, background, matter):
    """A local minimum needs W≥F, even if it was unstable in the parent run."""
    best = None
    for v, terms in rays(row):
        d = min(r["order"] for r, _ in terms)
        penalty = lower(-sum(scaled(r, d, t.scale).scale(w * sign).hi for r, w in terms))
        if penalty <= 0:
            continue
        k, value = split(project(background, v, t.scale))
        if k < d or value.hi <= 0:
            continue
        cap = upper(value.hi * t.scale.hi ** (k - d))
        threshold = lower(penalty / cap)
        if threshold > 0 and (best is None or threshold > best[0]):
            best = (
                threshold,
                {
                    "vector": list(v),
                    "degree": d,
                    "matter_order": k,
                    "penalty": str(penalty),
                    "cap": str(cap),
                    "weight_min": str(threshold),
                },
            )
    info = {
        "id": list(row["id"]),
        "dimension": row["dimension"],
        "by": "direction",
        "status": "open",
    }
    if best is None:
        return info
    f, data = best
    # Strict upper limit, including a possible zero eigenvalue at equality.
    limit = floor(nth(matter**4 / f, 4).hi) + 1
    check(matter**4 < limit**4 * f)
    if t.weight < f:
        info["status"] = "excluded"
    return info | {"direction": data, "limit": {"upper_ev": limit}}


def background(g, coupling, t):
    return vacuum_matrix(g, Box(*map(Q, coupling)), t.scale.power(2))


def coefficients(G, count, hi):
    """An upper bound on M_P² exp(count λ²) in eV². The period is 2π."""
    h = Q("6.62607015e-34")
    ev = Q("1.602176634e-19")
    mp2 = h * 299792458**5 / (4 * TAU_LO**2 * G * ev**2)
    return ceil(mp2 * exp_box(count * hi**2).hi)


def convert(n, constant, mass, g):
    # (Dbar^(n+2))^4 ≤ constant^4 mass^(4n) / ((2π)^(4n) g^n).
    a = Q(constant**4 * mass ** (4 * n), g**n)
    return {
        "reduced_ev": ceil(nth(a / TAU_LO ** (4 * n), 4 * (n + 2)).hi),
        "conventional_ev": ceil(nth(a, 4 * (n + 2)).hi),
    }


def coupled(n, constant, weight, g):
    """If H≤Dbar, a newly stabilized phase also requires this upper bound on μ."""
    a = Q(constant**4, g**n) / TAU_LO ** (4 * n)
    return floor(nth(a / weight ** (n + 2), 8).hi) + 1


def gravity(tests, constant, sign):
    out = {}
    for n in sorted({t["dimension"] for t in tests}):
        cases = [t for t in tests if t["dimension"] == n]
        if any("limit" not in t for t in cases):
            continue
        other = [t for t in cases if "direction" in t]
        motion = max((t["limit"]["upper_ev"] for t in cases if "direction" not in t), default=0)
        high = max((t["limit"]["upper_ev"] for t in other), default=0)
        total = max(high, motion)
        row = {
            "motion_ev": motion,
            "stability_ev": high,
            "upper_ev": total,
            "minimal": convert(n, constant, total, 1),
        }
        if motion:
            row["initial"] = convert(n, constant, motion, 1)
        if other:
            f = min(Q(t["direction"]["weight_min"]) for t in other)
            row["weight_min"] = str(f)
        if sign == 1:
            g = (n + 4) * (n + 1) // 2
            sub = min(high, coupled(n, constant, f, g)) if other else 0
            u = max(sub, motion)
            row["graviton"] = {
                "count": g,
                **convert(n, constant, total, g),
                "if_below_reduced": {
                    "stability_ev": sub,
                    "upper_ev": u,
                    **convert(n, constant, u, g),
                },
            }
        out[str(n)] = row
    return {"constant": str(constant), "dimensions": out}
