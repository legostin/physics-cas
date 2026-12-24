"""Exact projections on calibration cones and physical reconstruction of lifted points."""

from fractions import Fraction as Q
from itertools import product

from .calibrate_models import check
from .coherence_fit import solve
from .coherence_models import bounds
from .contrast import dot
from .latent_fit import strings
from .latent_lp import merge, negate, vector


def inequalities(p, tested=None):
    rows = list(p.fixed)
    for k in p.observed:
        r = p.table.observations[k].band
        rows.extend(((p.rows[k], Q(r.hi)), (negate(p.rows[k]), -Q(r.lo))))
    for k, band in sorted((tested or {}).items()):
        lo, hi = map(Q, bounds(band))
        rows.extend(((p.rows[k], hi), (negate(p.rows[k]), -lo)))
    if not rows:
        rows.append(((Q(0),) * p.size, Q(0)))
    return rows


def cones(p, tested=None):
    # Proportional drivers share a sign. The signs of the individual
    # dimensionless calibration coefficients always remain independent.
    directions = []
    ids = []
    for v in p.drivers.values():
        pivot = next(x for x in v if x)
        unit = tuple(x / pivot for x in v)
        if unit not in directions:
            directions.append(unit)
        ids.append((directions.index(unit), abs(pivot)))
    check(len(directions) <= 6, "Не более шести разных направлений калибровки")
    base = inequalities(p, tested)
    for mask in product((-1, 1), repeat=len(directions)):
        rows = list(base)
        for i, (j, scale) in enumerate(ids):
            head = tuple(-mask[j] * scale * x for x in directions[j])
            for side in (-1, 1):
                tail = tuple(Q(side * (i == k)) for k in range(len(ids)))
                rows.append((head + tail, Q(0)))
        yield mask, rows


def decode(p, point):
    x = point[: p.n]
    coeff = {}
    for i, (k, d) in enumerate(p.drivers.items()):
        v = dot(d, x)
        z = point[p.n + i]
        check(abs(z) <= abs(v))
        coeff[k] = str(z / v) if v else "0"
    return {"parameters": strings(x), "calibration": coeff}


def active(p, proof, tested=None):
    log = []
    kept = []
    for mask, rows in cones(p, tested):
        sol = solve(rows, (Q(0),) * p.size, proof)
        log.append({"signs": list(mask), **sol})
        if "point" in sol:
            kept.append((len(log) - 1, rows, vector(sol, "point")))
    return log, kept


def forecast(p, cells, target, proof):
    log = []
    for idx, rows, _ in cells:
        limits = []
        records = []
        for side in (-1, 1):
            goal = tuple(side * x for x in p.rows[target])
            sol = solve(rows, goal, proof, rays=True)
            limits.append(None if "ray" in sol else str(side * Q(sol["value"])))
            records.append(sol)
        log.append({"cell": idx, "range": limits, "bounds": records})
    return {"ranges": merge([entry["range"] for entry in log]), "branches": log}
