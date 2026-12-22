"""A waveform-independent exclusion for closed visible dynamics.

All devices may have different known FIR filters. Remove their delays and
multiply each channel by the other filters. This avoids deconvolution in
the noise calculation and leaves a common unknown scalar waveform.
"""

from fractions import Fraction as Q

import sympy as sp

from .contrast import dot
from .drive_fit import old
from .drive_inverse import align
from .passive_rank import radius


def apply(taps, series):
    return tuple(
        sum((w * series[i - j] for j, w in enumerate(taps[: i + 1])), Q(0))
        for i in range(len(series))
    )


def equalize(p, d):
    n, delays = align(p)
    aligned = []
    gains = []
    for j, lag in enumerate(delays):
        y = p.data[d.label][j :: p.size][lag : lag + n]
        kernel = (Q(1),) + (Q(0),) * (n - 1)
        for k, f in enumerate(p.filters):
            if k != j:
                kernel = apply(f[delays[k] :], kernel)
        aligned.append(apply(kernel, y))
        gains.append(sum(map(abs, kernel)))
    return tuple(zip(*aligned, strict=True)), tuple(gains)


def matrix(y, gains, w):
    # w^T y_t - (w^T A) y_{t-1} + rho w^T y_{t-2} = 0.
    # Absorb a separate maximum error amplifier into each coefficient.
    norm = dot(tuple(map(abs, w)), gains)
    zero = (Q(0),) * len(gains)
    rows = []
    for t, v in enumerate(y):
        last = y[t - 1] if t else zero
        prev = y[t - 2] if t >= 2 else zero
        rows.append(
            (
                dot(w, v) / norm,
                *(x / g for x, g in zip(last, gains, strict=True)),
                dot(w, prev) / norm,
            )
        )
    return rows


def directions(d):
    for column in sp.Matrix([d.direction]).nullspace():
        yield tuple(map(Q, column))


def proof(rows, saved):
    size = len(rows[0])
    ker = sp.Matrix(rows).nullspace()
    if ker:
        return {"lower": "0", "kernel": [str(v) for v in ker[0]]}
    # Bound |z_j| individually for ||H z||_infty <= 1. Summing is safe,
    # including when no single z attains all coordinate bounds together.
    bounds = []
    for j in range(size):
        s = tuple(int(i == j) for i in range(size))
        bounds.append(radius(rows, s, old(saved, "bounds", j)))
    return {"lower": str(1 / sum(Q(r["radius"]) for r in bounds)), "bounds": bounds}


def visible(p, saved=None):
    entries = []
    for d in p.devices:
        if d.direction and d.label in p.data:
            y, gains = equalize(p, d)
            for w in directions(d):
                rows = matrix(y, gains, w)
                record = proof(rows, old(saved, "trials", len(entries)))
                record.update(
                    run=d.label, transverse=list(map(str, w)), amplifiers=list(map(str, gains))
                )
                entries.append(record)
    if not entries:
        return None
    best = max(range(len(entries)), key=lambda i: Q(entries[i]["lower"]))
    lower = Q(entries[best]["lower"])
    return {"trials": entries, "best": best, "lower": str(lower), "excluded": lower > p.error}
