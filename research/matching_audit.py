"""Independent derivatives, projection of the original reference well, and finite steps."""

from fractions import Fraction as Q
from functools import lru_cache
from math import log, prod

from physics_cas import dilation as d
from physics_cas import flux
from physics_cas import flux_bounds as fb
from physics_cas import matching_search as ms
from physics_cas.casimir_shells import check

from .barrier_precision import REF, D, mp, potential
from .flux_audit import rad, real


def coordinates(row):
    return tuple(map(Q, row["center"]))


def original(reference):
    # Compare to the coarser point used by study 109. Work in its log
    # chart. Bound every length log by |relative change|/(1-|change|).
    c = coordinates(reference)
    first = fb.locate((1, 1, 79966))
    old = fb.certify((1, 1, 79966), first)
    deltas = [abs(x / y - 1) for x, y in zip(c[:7], first[:7], strict=True)]
    diffs = [u / (1 - u) for u in deltas]
    h = 100 * (sum(diffs) - diffs[5] + diffs[4])
    sh = 100 * sum(abs(u - v) for u, v in zip(c[7:], first[7:], strict=True))
    distance = h + sum(diffs[1:]) + sh + Q(reference["proof"]["position_error"])
    check(distance < Q(old["proof"]["radius"]))
    return str(fb.upper(distance, 18))


@lru_cache(maxsize=24)
def independent(c, xyz):
    z = [mp.log(real(v) / q) for v, q in zip(c[:7], REF, strict=True)] + list(map(real, c[7:]))
    energy, grad = potential(z, 0, 0, tuple(map(real, xyz)), order=112)
    unit = D * 8 * (2 * mp.pi) ** 8 * mp.mpf("1e36") / mp.fprod(REF)
    return energy * unit, max(map(abs, grad))


def check_center(row, ref, params):
    c = coordinates(row)
    x, y, g = map(Q, row["controls"])
    f, res = independent(c, (x, y, g))
    e = abs(f - params["energy"])
    v = abs(prod(ref[:6]) / prod(c[:6]) - 1 - Q(params["ppm"], 10**6))
    check(e < mp.mpf("1e-12") and v < Q(1, 10**15) and res < mp.mpf("1e-13"))
    return {
        "nearest_x": row["nearest_odd"],
        "energy_error": mp.nstr(e, 5),
        "gauge_error": mp.nstr(real(v), 5),
        "gradient": mp.nstr(res, 5),
    }


def secant(row, reference):
    """Re-solve the fields at four finite displacements. No inverse Jacobian."""
    x = float(Q(row["controls"][0]))
    ref = float(prod(reference[:6]))
    responses = {}
    for key, step in (("energy", 0.01), ("log_gauge_squared", 1.0e-6)):
        out = []
        for sign in (-1, 1):
            a = sign * step
            E = a if key == "energy" else 0
            p6 = ref / (1 + (a if key == "log_gauge_squared" else 0))
            lo, hi = sorted((int(abs(x) - 1) // 2, int(abs(x) - 1) // 2 + 1))
            samples = ms.samples(1 if x > 0 else -1, 0)
            start, end = samples[lo], samples[hi]
            q = ms.crossing(start, end, p6, E)
            val = ms.stationary(q.x, q.G, q.y)[1]
            check(abs(val - E) < 3.0e-8 and abs(q.volume / p6 - 1) < 3.0e-11)
            out.append([abs(q.x), q.G, q.lengths[6], prod(q.lengths)])
        approx = [log(b / a) / (2 * step) for a, b in zip(*out, strict=True)]
        for name, v in zip(
            ("log_abs_x", "log_G", "log_Z", "log_planck_squared"), approx, strict=True
        ):
            box = d.extract(row["response"][key], name)
            check(
                float(box.lo) < v < float(box.hi),
                f"{x}, {key}, {name}: {v} vs {float(box.lo)}, {float(box.hi)}",
            )
        responses[key] = [format(v, ".5g") for v in approx]
    return {"nearest_x": row["nearest_odd"], "estimates": responses}


def audit(results):
    base = results["demo"]["reference"]
    check(all(z["reference"] == base for z in results.values()))
    ref = coordinates(base)
    by_name = {}
    for name in ("demo", "positive", "exact", "more"):
        z = results[name]
        by_name[name] = [check_center(row, ref, z["input"]) for row in z["solutions"]]
    for name in ("demo", "positive", "exact"):
        for row in results[name]["solutions"]:
            x = abs(row["nearest_odd"])
            for control, observable, small in (
                ("energy", "log_planck_squared", 1),
                ("log_gauge_squared", "log_abs_x", -1),
            ):
                value = d.extract(row["response"][control], observable)
                check(value.scale(small if x == 43 else -small).lo > 0)
    lattice = {}
    origin = flux.energy(base)
    for k in ("tile", "back", "mirror", "far", "drift", "previous"):
        below, above = results[k]["sectors"]
        ratio = origin * d.inverse(flux.energy(above))
        lattice[k] = {"ratio": fb.emit(ratio, 7), "controls": [rad(below), rad(above)]}
    return {
        "original_chart_distance_upper": original(base),
        "continuous": by_name,
        "positive_trace_ppm_at_zero": [
            [i, round(1e6 * (float(prod(ref[:6])) / p.volume - 1))]
            for i, p in zip(range(1, ms.MAX_X + 1, 2), ms.samples(1, 0), strict=True)
        ],
        "precision": mp.dps,
        "steps": ["0.01", "0.000001"],
        "order": ["log_abs_x", "log_G", "log_Z", "log_planck_squared"],
        "finite_steps": [secant(row, ref) for row in results["exact"]["solutions"]],
        "lattice": lattice,
    }
