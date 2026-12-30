"""Direct finite-lattice check for the two-operator barrier experiment.

Enumeration uses integral squared auxiliary lengths in twelfths. No heat
integral here. The eighth derivative follows by repeated differentiation
of the inverse ninth power in the physical normal coordinate.
"""

from functools import lru_cache
from math import isqrt

import numpy as np

from physics_cas.second_order import lift


@lru_cache(maxsize=3)
def stencil(cut):
    limit = (12 * cut) ** 2
    result = []

    def odds(left, k):
        return range(1, isqrt(left) // (6 * k) + 1, 2)

    for s in odds(limit, 81):
        rest = limit - (6 * 81 * s) ** 2
        reach = isqrt(rest) // 1150
        # F times l, l = (6 t - 5 s) / 12, t and s odd. Both signs of l.
        for h in range(-reach, reach + 1):
            if (h + 5 * s) % 12 != 6:
                continue
            left = rest - (1150 * h) ** 2
            for u in odds(left, 158):
                ru = left - (6 * 158 * u) ** 2
                for v in odds(ru, 106):
                    rv = ru - (6 * 106 * v) ** 2
                    result.extend(
                        (u * u / 4, v * v / 4, h * h / 144, h * s / 24, s * s / 4, z * z / 4)
                        for z in odds(rv, 177)
                    )
    return np.array(result)


def derivative(n):
    # d^n/dz^n r^-9 = r^(-9-n) P_n(z/r). Take a further derivative.
    coeff = [1]
    for j in range(n):
        nxt = [0] * (j + 2)
        for k, c in enumerate(coeff):
            if k:
                nxt[k - 1] += c * k
            nxt[k + 1] -= c * (9 + j + k)
        coeff = nxt
    return tuple(coeff)


P = derivative(8)[::2]


def direct(lengths, shear, cut):
    u, v, f, w, z = lengths
    # Use the Gram entries as local variables only for the finite moment sum.
    q = (u * u, v * v, f * f, 2 * f * shear * w, w * w * (1 + shear * shear), z * z)
    mat = stencil(cut)
    r = mat @ np.array([p.value for p in q])
    t = mat[:, 5] * q[5].value
    p = 16 * r ** (-5.5)

    def jet(value, first, second):
        return lift(q, np.sum(value), first @ mat, mat.T @ (mat * second[:, None]))

    base = jet(p, -5.5 * p / r, 5.5 * 6.5 * p / (r * r))
    # Separate powers of Z to keep their derivatives out of r.
    powers = t / r
    wave = 0.0
    for j, c in enumerate(P):
        h = -8.5 - j
        value = (16 * c) * r ** (-8.5) * powers**j
        wave += jet(value, h * value / r, h * (h - 1) * value / (r * r)) * (z / z.value) ** (2 * j)
    return base, wave * (8 / 9) / z
