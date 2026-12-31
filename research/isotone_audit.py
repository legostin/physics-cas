"""Independent order enumeration and a second evaluation of the potential."""

from fractions import Fraction as Q
from math import prod

from physics_cas import dilation as d
from physics_cas import flux
from physics_cas import isotone_search as search
from physics_cas.casimir_shells import check
from physics_cas.vacuum_series import Box

from .barrier_precision import mp
from .flux_audit import rad
from .isotone_reference import cases, cross
from .matching_audit import original


def midpoint(row):
    x = tuple(map(Q, row["center"][:7]))
    return prod(x[:6]), prod(x)


def projection(row, base, triple, ref):
    # Central values in a second set of units. Interval monomials
    # themselves are computed independently in the field log chart.
    p, v = midpoint(row)
    p0, v0 = midpoint(base)
    energy = sum(map(Q, row["energy"])) / 2
    values = (energy * (v / v0) ** (2 if ref else 0), p0 / p, v / v0)
    check(all(Q(lo) <= x <= Q(hi) for x, (lo, hi) in zip(values, triple, strict=True)))
    for j, k in ((1, "gauge_squared"), (2, "planck_squared")):
        a = d.extract(row["observables"], k)
        b = d.extract(d.quantities(base), k)
        ratio = a * d.inverse(b)
        lo, hi = map(Q, triple[j])
        check(max(ratio.lo, lo) <= min(ratio.hi, hi))
    check(flux.project(row["raw"]) == tuple(row["flux"]))


def audit(results):
    scan = {}
    unique = {}
    base = results["demo"]["reference"]
    checked_orders = []
    for name, r in sorted(results.items()):
        spec = r["input"]
        if spec["mode"] == "scan":
            data = search.within(spec["ppm"], spec["positive"])
            scan[name] = {"candidates": len(data), "selected": len(r["minima"])}
        if "minima" in r:
            check(r["reference"] == base)
            for row, triple in zip(r["minima"], r["observations"], strict=True):
                t = tuple(row["flux"])
                check(row == unique.setdefault(t, row))
                projection(row, base, triple, spec["energy"] == "reference")
        if len(r["observations"]) <= 5:
            table = [[Box(*map(Q, v)) for v in row] for row in r["observations"]]
            cross(table, r)
            checked_orders.append(name)
    return {
        "precision": mp.dps,
        "grid_size": len(search.grid()),
        "scan": scan,
        "reference_chart_distance_upper": original(base),
        "minima": [rad(unique[t]) for t in sorted(unique)],
        "rank_enumeration": {"examples": checked_orders, "random": cases()},
    }
