"""Sparse Taylor-Fourier coefficients for the entire product of heat kernels."""

from fractions import Fraction as Q

from .casimir_profiles import ONE, ZERO, harmonics
from .casimir_shells import GRID, constant
from .evolve_model import outward


def expansion(blocks, x, order):
    """Group every coefficient by the list of radial log derivatives.

    Keep both signs of a wave during convolution. Only nonconstant
    frequencies are returned, one entry per cosine including its reflection.
    """
    traces = {}
    for b in blocks:
        a = b.amplitude(x)
        for k, terms in enumerate(harmonics(b, order), 1):
            amp = a.power(k)
            for u, v, c in terms:
                key = (k * b.weight, k, u, v)
                traces[key] = outward(traces.get(key, ZERO) + amp.scale(c), GRID)
    layer = {(0, (), 0, 0): ONE}
    step = 0
    while layer:
        step += 1
        nxt = {}
        for (d, parts, u, v), c in layer.items():
            for (j, k, r, t), e in traces.items():
                if d + j > order:
                    continue
                key = (d + j, tuple(sorted((*parts, k))), u + r, v + t)
                nxt[key] = outward(nxt.get(key, ZERO) + (c * e).scale(Q(1, step)), GRID)
        for (d, parts, u, v), c in nxt.items():
            if u > 0 or (u == 0 and v > 0):
                yield d, parts, u, v, c.scale(2)
        layer = nxt


def coefficients(blocks, x, order, cut):
    n = sum(b.group.order for b in blocks)
    co = {}
    for d, parts, u, v, c in expansion(blocks, x, order):
        key = d, u, v
        co[key] = outward(co.get(key, ZERO) + constant(n, cut, parts) * c, GRID)
    return co
