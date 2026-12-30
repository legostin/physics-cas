"""Reduced homogeneous potential of De Luca, Silverstein and Torroba.

Model conventions and input data: arXiv:2612.30255, sections 2-4 and 5.6,
and gbdl/ds-frontier at 17e778f1a80e3e3f0ec495c77283360f00e2feb4.
Independent coordinates and differentiation. Both Wilson coefficients
are in the action convention. See research/107-barrier.md for the units.
"""

from math import expm1, gamma, log, pi

import numpy as np

from . import barrier_heat
from .second_order import variables

PERIODS = np.array((1681871.0, 8275.79, 185.290139, 122.606849, 1243.45366, 93.222734, 196.476972))
D = 2.58348126682962e-17
CHARGE = (2 * pi) ** 3
WEIGHT = 64 * (2 * pi) ** 8 * gamma(5.5) / pi**5.5
SCALES = np.array([1e31, 1e4])
OFFSET = log(
    PERIODS[4] ** 2 * PERIODS[2] * PERIODS[3] * PERIODS[6] / (2 * CHARGE * PERIODS[0] * PERIODS[1])
)
VOLUME = np.array([-0.01, 0.0, 2.0, 2.0, 3.0, 1.0, 2.0, 0.0, 0.0, 0.0])
MINIMUM = np.zeros(10)
MINIMUM[0] = OFFSET * 100


def fields(y):
    """Replace the stiff mismatch of two fluxes with 100 log(a/g)."""
    h, y1, u, v, f, w, z, dx, dy, dw = y
    x = OFFSET + u + v + 2 * f + z - y1 - 0.01 * h
    return (x, y1, u, v, f, w, z), (0.01 * dx, 0.01 * dy, 0.01 * dw)


def physical(y):
    logs, shifts = fields(y)
    return PERIODS * np.exp(logs), np.array(shifts)


def coordinates(lengths, shifts):
    x, y, u, v, f, w, z = np.log(np.asarray(lengths) / PERIODS)
    return np.array(
        [100 * (OFFSET + u + v + 2 * f + z - x - y), y, u, v, f, w, z, *(100 * np.asarray(shifts))]
    )


def saddle_guess():
    return coordinates(
        (2183658, 9160.28, 203.885, 131.602, 1320.97, 105.302, 211.860), (5e-8, 7.2e-6, -4.8e-4)
    )


def pieces(y, winding=barrier_heat.evaluate, *, flux=(1, 1, 79966), **kwargs):
    """Reference, smooth curvature term, reflected winding term and b curvature."""
    raw = variables(y)
    logs, (dx, dy, dw) = fields(raw)
    x, Y, u, v, f, w, z = tuple(float(a) * b.exp() for a, b in zip(PERIODS, logs, strict=True))
    factor = (-sum(logs)).exp() / D
    g = 8 * CHARGE / (u * v * f * z)
    r = (0.01 * raw[0]).exp()
    mismatch = r.unary(expm1(0.01 * raw[0].value), 1, 0)
    # The first two entries measure n_i in units of 2/3. The winding
    # geometry here assumes the same p'_3=20/3 in every sector.
    n1, n2, geff = flux
    first = (2 * CHARGE / 3 * n1) / (x * v * w * z) - g * dw * dx
    second = (2 * CHARGE / 3 * n2) / (Y * u * w * z) + g * dw * dy
    third = (geff * CHARGE) / (x * Y * f * z) - g * dx * dy
    detuning = g**2 * (mismatch**2 + dx**2 + dy**2 + dw**2)
    gauge = (2 * CHARGE / 3) / (z * (x * u) ** 2)
    tree = 0.25 * (detuning + first**2 + second**2 + third**2) + gauge
    norm, wall = winding((u, v, f, w, z), dw, **kwargs)
    reference = factor * (tree - WEIGHT * norm)
    bulk = factor * (g * r) ** 8 * ((11 / 4) ** 2 / 4 * float(SCALES[0]) / 0.75**6)
    perturbation = factor * wall * (WEIGHT * float(SCALES[1]) / 0.5**7)
    # The transverse wall amplitude b is exactly even and has no mixing at zero.
    a, b, c, d = x.value, Y.value, f.value, z.value
    curvature = (
        factor.value * CHARGE * (64 / (d * (a * b) ** 2) + 16 * third.value / (a * b * c * d))
    )
    return reference, bulk, perturbation, curvature
