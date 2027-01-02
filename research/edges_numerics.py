"""An independent Simpson grid, root search and physical geodesics checks."""

from fractions import Fraction as Q
from math import sinh

from physics_cas.edges import HIGH, LOW, check
from physics_cas.edges_enclose import enclose

from .beams_numerics import compare, grid, simpson, tune


def sampled(e, steps):
    f, g, k, m = grid(steps)
    check(abs(m - 0.75) < 1e-10)
    m = 0.75
    xs = [e * e * b - v for b, v in zip(g, k, strict=True)]
    i = max(range(len(xs)), key=xs.__getitem__)
    x, y, z = xs[i - 1 : i + 2]
    # Resolve a peak between grid nodes. The cell enclosures below never rely on this estimate.
    bend = x - 2 * y + z
    maximum = y - (z - x) ** 2 / (8 * bend) if bend < 0 else y
    p = simpson([2 * (sinh(e * t) / e) ** 2 for t, _, _ in f])

    def add(mu, x):
        v = mu * e * e * x
        return mu * x * (2 - v) / (1 - v) ** 2

    def gap(n, a):
        return (n - 2) * add(a, m) + 2 * simpson([add(a, y) for y in g]) - 2 * p

    a = 1 / maximum
    q = simpson([add(a, y) for y in g])
    r = add(a, m)
    cut = 2 + 2 * (p - q) / r
    check(gap(cut - 0.0001, a) < 0 < gap(cut + 0.0001, a))
    check(gap(2, a) < 0 < gap(3, a))
    return maximum, (p, q, r), cut


def inside(x, b):
    return float(b[0]) - 2e-15 <= x <= float(b[1]) + 2e-15


def interval_rows():
    rows = []
    for e in (Q(1), Q(3, 4), Q(1, 2), Q(1, 4), Q(1, 16), Q(1, 65536)):
        mx, t, c = sampled(float(e), 4096)
        bits = 18 if e == 1 else 15
        peak, b = enclose(e, bits)
        check(inside(mx, peak) and all(inside(x, z) for x, z in zip(t, b, strict=True)))
        (l, h), (q, u), (r, s) = b
        low, high = 2 + 2 * (l - u) / s, 2 + 2 * (h - q) / r
        check(2 < low < c < high < 3 and high - low < Q(1, 1000))
        rows.append(
            {
                "epsilon": str(e),
                "cells": 2**bits,
                "critical_bracket": [str(low), str(high)],
                "simpson_rate": f"{c:.6f}",
                "interpolated_peak": f"{mx:.6f}",
                "sampled_normalized": [f"{i:.8g}" for i in t],
            }
        )
    return rows


def measurements():
    cases = []
    for e in (1.0, 0.5, 1 / 16):
        _, (p, _, _), _ = sampled(e, 2048)
        lim = 4 * p / 3
        runs = []
        for n in (3, 4, 6, 10, 20, 37, 100, 1000, 10000):
            a = tune(512, n, e)[0]
            scaled = a * (n - 1)
            check(float(LOW) <= scaled <= float(HIGH))
            err = lim - scaled
            check(-1e-12 <= err <= 1.5 * float(HIGH) ** 2 * e**2 / (n - 1) + 1e-12)
            runs.append({"n": n, "mu": f"{a:.9g}", "scaled": f"{scaled:.9g}"})
        cases.append({"epsilon": str(Q(e)), "limit": f"{lim:.9g}", "rows": runs})
    return cases


def checks():
    integration = []
    for e in (1.0, 0.5, 1 / 16, 1 / 65536):
        z = compare(3, e, 2048)
        check(z["minimum"] > 0 and z["matrices"][0][2] < 0 and z["mismatch"] < 4e-9)
        check(z["a"] < 7 / 120)
        integration.append(
            {
                "epsilon": str(Q(e)),
                "steps_per_edge": 2048,
                "mu": f"{z['a']:.8g}",
                "sampled_minimum": f"{z['minimum']:.6g}",
                "matrix": [f"{x:.6g}" for x in z["matrices"][0]],
                "residual_below": "4e-9",
            }
        )
    return {
        "scope": "Point samples and direct RK4 transfers are floating checks. Critical brackets use outward integer rounding. The Lean bridge is conditional on the three normalized interval bounds.",
        "critical": interval_rows(),
        "large_n": measurements(),
        "shooting_n3": integration,
    }
