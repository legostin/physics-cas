"""Separate first derivatives in the original coordinates and discrete checks."""

from fractions import Fraction as Q
from itertools import pairwise, product

import numpy as np

from physics_cas import barrier_model as model
from physics_cas import flux, flux_bounds
from physics_cas.box_jet import ONE, ZERO
from physics_cas.casimir_shells import check
from physics_cas.vacuum_series import Box

from .barrier_precision import REF, D, R, mp, potential


def real(x):
    q = Q(x)
    return R(q.numerator) / q.denominator


def rad(row):
    """Independent quadrature in log lengths. Check all first derivatives."""
    t = tuple(row["flux"])
    c = tuple(map(Q, row["center"]))
    d = flux_bounds.data(t, c)
    x = [mp.log(real(v) / f) for v, f in zip(c[:7], REF, strict=True)] + list(map(real, c[7:]))
    f, grad = potential(x, 0, 0, t, order=112)
    energy = f * D * 8 * (2 * mp.pi) ** 8 * R("1e36") / mp.fprod(REF)
    e = flux.energy(row)
    check(real(e.lo) < energy < real(e.hi))
    orig = [
        -grad[0] / 100,
        grad[1] - grad[0],
        grad[2] + grad[0],
        grad[3] + grad[0],
        grad[4] + 2 * grad[0],
        grad[5],
        grad[6] + grad[0],
        *(v / 100 for v in grad[7:]),
    ]
    jet = d.energy
    discrepancy = R(0)
    for v, y in zip(
        [jet.value] + [jet.grad.get(i, ZERO) for i in range(10)], [f, *orig], strict=True
    ):
        check(real(v.lo) / ONE - real(d.error) <= y <= real(v.hi) / ONE + real(d.error))
        discrepancy = max(discrepancy, abs(y - real(v.lo) / ONE))
    check(max(map(abs, grad)) < R("1e-11"))
    # The floating calculation is independent of the rational LDL and
    # Gram arguments. Here it checks all pulled-back second derivatives.
    z = model.coordinates(list(map(float, c[:7])), list(map(float, c[7:])))
    simple, _, _, wall = model.pieces(z, flux=t, order=80, wide=True)
    m = row["proof"]["gram"]
    check(np.max(np.abs(np.array(m["hessian"]) / m["grid"] - simple.hess)) < 1e-9)
    check(wall > float(Q(row["proof"]["wall_floor"])))
    check(np.linalg.eigvalsh(simple.hess)[0] > float(Q(row["proof"]["center_floor"])))
    return {
        "flux": list(t),
        "at_center": mp.nstr(energy, 21),
        "independent_gradient_below": "1e-11",
        "max_value_or_gradient_difference": mp.nstr(discrepancy, 6),
    }


def samples():
    # Construct directly from the two cosets, not from the projected formula.
    seen = set()
    for h in (0, 4):
        for i, j, k, l, m in product(range(-3, 4), repeat=5):
            a, b, u, v, g = p = (h + 8 * i, h + 8 * j, h + 8 * k, h + 8 * l, 4 - h + 8 * m)
            x = Q(3, 2) * (a + Q(5, 6) * u)
            y = Q(3, 2) * (b + Q(5, 6) * v)
            z = g - Q(u * v, 8)
            check(all(t.denominator == 1 for t in (x, y, z)))
            d = flux.coordinates(p)
            check(d["flux"] == [x, y, z] and flux.image(*d["flux"]))
            seen.add(tuple(d["flux"]))
    return {"raw_count": 2 * 7**5, "distinct_projections": len(seen)}


def pair(a, b):
    # If independent additive shifts are allowed in units of each local
    # Casimir scale, order survives below this common ppm threshold.
    gap = flux.energy(b) - flux.energy(a)
    den = Box(*map(Q, a["casimir"])) + Box(*map(Q, b["casimir"]))
    check(gap.lo > 0)
    return {
        "gap": gap.record(),
        "ppm_boundary": flux_bounds.emit(gap * Box(10**6 / den.hi, 10**6 / den.lo), 9),
    }


def audit(results):
    groups = ("demo", "near", "control", "other")
    independent = {}
    for k in groups:
        group = results[k]
        for row in group["rows"]:
            t = tuple(row["flux"])
            if t not in independent:
                independent[t] = rad(row)

    def panel(key):
        rows = results[key]["rows"]
        return {"baseline": pair(rows[0], rows[2]), "split": [pair(*p) for p in pairwise(rows)]}

    near, demo = panel("near"), panel("demo")
    # Directly compare every published benchmark at the quoted precision.
    first, _, last = map(flux.energy, results["demo"]["rows"])
    for box, quoted in (
        (first, -115),
        (last, 442),
        (last - first, 557),
        (Box(*map(Q, near["baseline"]["gap"])), 455),
    ):
        check(round(100 * box.lo) == round(100 * box.hi) == quoted)
    for block in (near, demo):
        big = Q(block["baseline"]["gap"][0])
        check(all(Q(g["gap"][1]) * 1000 < 503 * big for g in block["split"]))
    mismatch = results["control"]["same_minus_opposite"]
    check(Q("0.000005352440") < Q(mismatch[0]) <= Q(mismatch[1]) < Q("0.000005352443"))
    return {
        "scope": "reference mean potential, fixed flux in each minimisation",
        "units": "10^-36 M4^4",
        "near_zero": demo,
        "near_paper_minimum": near,
        "sign_control_only": mismatch,
        "sampling": samples(),
        "independent": {
            "precision": mp.dps,
            "nodes_per_half": 112,
            "observations": list(independent.values()),
            "hessian_agreement": "1e-9",
            "first_derivatives_in_enclosures": True,
        },
        "scale_comparison": "279 ppm in the separate reference-sector EFT analysis is not an error bound here",
    }
