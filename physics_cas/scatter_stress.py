"""Construct a lossless isospectral rival and bound its discrepancy on an entire circle."""

from fractions import Fraction as Q

import sympy as sp

from .enclose_family import Band
from .interval_design import choose
from .rational_box import Ratio
from .scatter_flux import envelope, transfer
from .scatter_inverse import impedance, strings, x


def difference(r, s):
    a, d, b, _ = transfer(r)

    def intensity(c):
        return sum(
            v * w * s ** (i + j) * sp.chebyshevt(abs(i - j), x)
            for i, v in enumerate(c)
            for j, w in enumerate(c)
        )

    return (intensity(a) - intensity(b)).expand(), intensity(d).expand()


def stress(p, r):
    rival = r[::-1]
    s = p.sweep[0]
    top, bottom = difference(r, s)
    f = Ratio.compile(top, bottom, (x,))
    halves = [f.bounds((Band(Q(j), Q(j + 1)),)) for j in (-1, 0)]
    out = {
        "reversed": strings(impedance(p.left, rival)),
        "radius": str(s),
        "distinct": r != rival,
        "status": "unresolved",
    }
    if all(halves):
        span = halves[0].hull(halves[1])
        out["difference"] = span.show()
        if max(abs(span.lo), abs(span.hi)) <= 2 * p.stress:
            out["status"] = "overlap_everywhere"
    # Separate counterfactual design. Never reintroduce a rejected profile
    # into the original exact inverse or treat it as a second measurement.
    table = {
        k: {label: envelope(model, pt) for label, pt in p.points.items()}
        for k, model in (("profile", r), ("reversed", rival))
    }
    out["experiment"] = choose(p, table, {})
    out["forecasts"] = table
    return out
