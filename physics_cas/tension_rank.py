"""Search for Fourier contrasts that eliminate the unknown local tensions."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial

import sympy as sp

from .casimir_shells import check, lower, upper
from .evolve_model import outward
from .tension_ewald import UNIT, inv
from .tension_waves import factors, modes, partitions, sector, tension
from .vacuum_series import Box


def degree(w):
    return abs(w[0]) + abs(w[1])


def weight(w):
    return factorial(abs(w[0])) * factorial(abs(w[1]))


def reciprocal(w):
    check(w.lo * w.hi > 0)
    if w.hi < 0:
        return inv(w.scale(-1)).scale(-1)
    return inv(w)


def entry(v):
    series, lattice, angular, norm = v
    return {
        "series": [w.record() for w in series],
        "lattice": str(lattice),
        "analytic": str(angular),
        "value": norm.record(),
    }


@lru_cache(maxsize=128)
def columns(group, masks, order, limit, cut, depth, top):
    t = tuple(sector(group, m, order, limit, cut, depth, top) for m in masks)
    return tuple(
        (w, tension(w, 1, order, top), tuple(d[w] for d in t)) for w in modes(group, limit)
    )


def expand(group, masks, order, limit, cut, depth, top):
    rows = []
    for w, local, c in columns(group, masks, order, limit, cut, depth, top):
        r = {
            "wave": list(w),
            "degree": degree(w),
            "volume": entry(local),
            "shapes": [entry(x) for x in c],
            "ratio": None,
            "cost": None,
        }
        if local[-1].lo * local[-1].hi > 0:
            t = reciprocal(local[-1])
            r["ratio"] = [outward(v[-1] * t, UNIT).record() for v in c]
            r["cost"] = str(upper(t.absolute().hi * weight(w), UNIT))
        rows.append(r)
    return rows


def restriction(row, tensions):
    k = row["degree"]
    if len(tensions) == 2:
        return k % 2, 1
    return 0, tensions[0] ** k


def pair(a, b, tensions, top):
    if a["ratio"] is None or b["ratio"] is None:
        return None
    p, s = restriction(a, tensions)
    q, t = restriction(b, tensions)
    if p != q:
        return None
    order = max(a["degree"], b["degree"])
    cost = sum(Q(r["cost"]) * (top / 4) ** (order - r["degree"]) for r in (a, b))

    def box(z):
        return Box(*map(Q, z))

    delta = tuple(
        box(x).scale(s) - box(y).scale(t) for x, y in zip(a["ratio"], b["ratio"], strict=True)
    )
    return {
        "waves": [a["wave"], b["wave"]],
        "signs": [s, -t],
        "order": order,
        "cost": str(cost),
        "delta": [v.record() for v in delta],
    }


def floor_rank(lines, top):
    a, b = lines
    (x, y), (u, v) = ((Box(*map(Q, t)) for t in row["delta"]) for row in lines)
    det = x * v - y * u
    if det.lo <= 0 <= det.hi:
        return None
    p = max(row["order"] for row in lines)
    s, t = [Q(row["cost"]) * (top / 4) ** (p - row["order"]) for row in lines]
    C = max(v.absolute().hi * s + y.absolute().hi * t, u.absolute().hi * s + x.absolute().hi * t)
    d = det.absolute().lo
    return {
        "order": p,
        "det": det.record(),
        "cost": str(C),
        "pivot": str(d),
        "lower": str(lower(d / C, UNIT)),
        "rows": [a, b],
    }


def floor_sign(row):
    ds = [Box(*map(Q, t)) for t in row["delta"]]
    if not (all(v.lo > 0 for v in ds) or all(v.hi < 0 for v in ds)):
        return None
    p = min(v.absolute().lo for v in ds)
    return {
        "order": row["order"],
        "det": None,
        "cost": row["cost"],
        "pivot": str(p),
        "lower": str(lower(p / Q(row["cost"]), UNIT)),
        "rows": [row],
    }


def search(rows, tensions, top, orientation):
    contrasts = []
    for a, b in combinations(rows, 2):
        t = pair(a, b, tensions, top)
        if t:
            contrasts.append(t)
    if not rows or orientation == "same" or len(rows[0]["shapes"]) == 1:
        proofs = (floor_sign(z) for z in contrasts)
    else:
        proofs = (floor_rank(z, top) for z in combinations(contrasts, 2))
    valid = [z for z in proofs if z and Q(z["lower"]) > 0]
    best = min(valid, key=lambda z: (z["order"], -Q(z["lower"])), default=None)
    return {"contrasts": len(contrasts), "solutions": len(valid), "witness": best}


@lru_cache(maxsize=128)
def spaces(group, masks, limit):
    """Span at k, including earlier terms of this parity multiplied by even scalars."""
    out = []
    for k in range(1, limit + 1):
        waves = [w for w in modes(group, k) if (k - degree(w)) % 2 == 0]
        basis = []
        if waves:
            for mask in masks:
                for j in range(k, 0, -2):
                    for p in partitions(j):
                        a = factors(group, mask, p)
                        basis.append([a.get(w, 0) for w in waves])
        matrix = sp.Matrix(basis)
        reduced, pivots = matrix.rref()
        rank = len(pivots)
        primal = matrix.T.rref()[1]
        core = matrix.extract(primal, pivots)
        det = int(core.det()) if rank else 1
        check(det)
        out.append(
            {
                "order": k,
                "waves": [list(w) for w in waves],
                "rank": rank,
                "rows": len(basis),
                "pivots": list(pivots),
                "generators": list(primal),
                "minor": str(det),
                "basis": [[str(t) for t in reduced.row(i)] for i in range(rank)],
            }
        )
    return out
