"""Metric-only data from the closed-form exterior, independent of the radial integrator."""

import argparse
from math import factorial
from pathlib import Path

import sympy as sp

from physics_cas.lab import encode, write_file


def coefficients(order=12):
    # y = (1 - 7/rho)^(1/3), anchor rho=8, areal radius r=4.
    y = sp.Symbol("y")
    rho = 7 / (1 - y**3)
    r = y * rho
    redshift = (1 - sp.Rational(189, 25) / rho) * y
    dr = r.diff(y)
    H = sp.cancel(dr / rho.diff(y))
    q = sp.Rational(42, 5)
    y0 = sp.Rational(1, 2)

    def expand(expr, log=False):
        # Repeated ordinary derivatives in areal radius, with additive log constant set to zero.
        out = []
        for k in range(order + 1):
            value = 0 if log and not k else sp.cancel(expr.subs(y, y0)) / factorial(k)
            out.append(str(value))
            if k < order:
                expr = sp.factor(expr.diff(y) / dr / (expr if log and not k else 1))
        return out

    return {
        "norm": expand(redshift * H**2),
        "lapse": expand(1 / H, log=True),
        "clock": expand(redshift / redshift.subs(y, y0)),
        "scalar": expand(4 * y**2, log=True),
        "electric": expand(q / rho**2),
        "field2": expand(-2 * q**2 / rho**4),
    }


def metric_only(values):
    return {
        "dimension": 4,
        "measurements": {
            "exterior": {
                "radius": "4",
                "electric": "42/5",
                "magnetic": "0",
                "norm": values["norm"],
                "lapse": values["lapse"],
            }
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    write_file(args.output, encode(metric_only(coefficients())))
