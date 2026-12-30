"""Stationary energy responses as work integrals on coefficient space.

The effect of one term can be many orders of magnitude smaller than a unit
in the last place of the unperturbed stationary energy. A rectangle integral
of the mixed response avoids subtracting four almost equal energies.
"""

from math import fsum

import numpy as np


def work(family, low, high, change, order):
    """Signed change in the height between two stationary branches in two controls."""
    if len(low.controls) != 2 or not np.array_equal(low.controls, high.controls) or order < 1:
        raise ValueError("Нужны две общие начальные координаты параметров и узлы интегрирования")
    u, v = change
    s, w = np.polynomial.legendre.leggauss(order)
    nodes = list(zip((s + 1) / 2, w / 2, strict=True))

    def pair(x, y):
        c = low.controls + np.array([x * u, y * v])
        a = family.at(low.y, c, 0)
        b = family.at(high.y, c, 1)
        return a, b

    def direct(i, x):
        a, b = pair(x, 0) if i == 0 else pair(0, x)
        return b.terms[i].value - a.terms[i].value

    def interaction(x, y):
        a, b = pair(x, y)
        return b.response()[0, 1] - a.response()[0, 1]

    first = u * fsum(z * direct(0, x) for x, z in nodes) if u else 0.0
    second = v * fsum(z * direct(1, y) for y, z in nodes) if v else 0.0
    cross = (
        u * v * fsum(z * t * interaction(x, y) for x, z in nodes for y, t in nodes)
        if u and v
        else 0.0
    )
    return float(first), float(second), float(cross), fsum((first, second, cross))
