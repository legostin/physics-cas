"""Independent scale checks against the original field derivatives."""

from fractions import Fraction as Q
from itertools import product
from math import gcd

import numpy as np

from physics_cas import barrier_model as model
from physics_cas import dilation, flux, flux_bounds
from physics_cas.casimir_shells import check

from .flux_audit import rad


def verify_line(row, obs):
    c = np.array([float(Q(t)) for t in row["center"]])
    y = model.coordinates(c[:7], c[7:])
    f, b, w, _ = model.pieces(y, flux=tuple(row["flux"]), order=92, wide=True)
    # At tau=log t the three exponents in the search are (0,1,-2).
    # X grows as t^(5/3) and Y through Z grow as t^(2/3).
    v = np.array([100, *([2 / 3] * 6), -y[7], 0, 0])

    def second(a):
        return v @ a.hess @ v + y[7] * a.grad[7]

    for a, r in ((b, -19), (w, -53 / 3)):
        check(abs(a.grad @ v / a.value - r) < 1e-8)
        check(abs(second(a) / a.value - r**2) < 1e-6)
    x, yy, u, v2, F, _, z = c[:7]
    ell = 8 * model.CHARGE / (u * v2 * F * z)
    norm = np.exp(-sum(model.fields(y)[0])) / model.D
    curvature = second(f) / (ell**2 * norm)
    check(abs(curvature - float(Q(obs["curvature"][0]))) < 1e-10)
    g = 8 * (2 * np.pi) ** 7 / np.prod(c[:6])
    mass = np.prod(c[:7]) / (8 * (2 * np.pi) ** 8)
    ratio = (4 * F / (x * yy)) / ell
    check(abs(g * mass * 2 * np.pi / z - 1) < 1e-13)
    for val, key in ((g, "gauge_squared"), (mass, "planck_squared"), (ratio, "ratio")):
        check(abs(val / float(Q(obs[key][0])) - 1) < 1e-10)
    return {
        "curvature_agreement": "1e-10",
        "correction_slopes": ["-19", "-53/3"],
        "second_derivative_relative_to_value": "1e-6",
    }


def cube(r):
    # Brute force does not use the inverted basis.
    rows = r["input"]["nuisance"]
    found = set()
    for d in product(range(-5, 6), repeat=3):
        if gcd(*d) != 1:
            continue
        proj = {sum(i * Q(j) for i, j in zip(d, z, strict=True)) for z in rows}
        if len(proj) == 2:
            found.add(d)
    verified = {tuple(sign * t for t in z["direction"]) for z in r["lines"] for sign in (-1, 1)}
    check(found == verified)
    return len(found) // 2


def audit(r):
    checks = {}
    for name in ("origin", "middle", "small"):
        row = r[name]["row"]
        checks[name] = rad(row) | verify_line(row, r[name]["observables"])

    def ratio(a, b, key):
        def field(k):
            if key == "energy":
                return flux.energy(r[k]["row"])
            return dilation.extract(r[k]["observables"], key)

        return flux_bounds.emit(field(a) * dilation.inverse(field(b)), 11)

    factor = ratio("middle", "small", "energy")
    check(267 < Q(factor[0]) <= Q(factor[1]) < 268)
    return {
        "independent": checks,
        "primitive_radius_five": {k: cube(r[k]) for k in ("demo", "bulk", "wall", "both")},
        "middle_over_small_energy": factor,
        "relative_to_origin": {
            name: {
                k: ratio(name, "origin", k) for k in ("energy", "gauge_squared", "planck_squared")
            }
            for name in ("middle", "small")
        },
    }
