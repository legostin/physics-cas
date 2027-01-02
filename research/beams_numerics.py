"""Independent integration of the physical rays and their longitudinal clock.

The optical construction uses three elementary positive functions. Here we
shoot through the corresponding tidal fields, with no endpoint formula in
the integrator. The central flat piece is an exact free drift.
"""

from functools import lru_cache
from math import exp, fsum, sinh, sqrt

import numpy as np

from physics_cas.beams import check


def transition(t):
    """S, S', S'' with derivatives of the bounded sigmoid."""
    if t <= 0:
        return 0.0, 0.0, 0.0
    if t >= 1:
        return 1.0, 0.0, 0.0
    L = 1 / (1 - t) - 1 / t
    z = exp(-abs(L))
    y = 1 / (1 + z) if L >= 0 else z / (1 + z)
    if z == 0:
        return y, 0.0, 0.0
    p = 1 / (1 - t) ** 2 + 1 / t**2
    q = 2 / (1 - t) ** 3 - 2 / t**3
    f = z / (1 + z) ** 2
    return y, f * p, f * (q + (1 - 2 * y) * p * p)


def bump(t):
    if t <= 0.5:
        y, d, g = transition(4 * t)
        return y, 4 * d, 16 * g
    y, d, g = transition(4 * (1 - t))
    return y, -4 * d, 16 * g


def tilt(t):
    y, d, g = bump(t)
    return (t - 0.5) * y, y + (t - 0.5) * d, 2 * d + (t - 0.5) * g


def simpson(y):
    total = np.sum if isinstance(y, np.ndarray) else fsum
    return (y[0] + y[-1] + 4 * total(y[1:-1:2]) + 2 * total(y[2:-1:2])) / (3 * (len(y) - 1))


@lru_cache(maxsize=8)
def grid(steps):
    """One end of the pulse with RK midpoints and a Simpson double primitive."""
    m = 2 * steps
    check(steps >= 32 and steps % 4 == 0)
    ts = [i / m for i in range(m + 1)]
    tab = [bump(t)[0] for t in ts]
    integ = [0.0] * (m + 1)
    moment = [0.0] * (m + 1)
    for i in range(2, m + 1, 2):
        a, b, c = [tab[j] / (3 * m) for j in range(i - 2, i + 1)]
        integ[i] = integ[i - 2] + a + 4 * b + c
        moment[i] = moment[i - 2] + a * ts[i - 2] + 4 * b * ts[i - 1] + c * ts[i]

    def second(j):
        if j <= 0:
            return 0.0
        i = min(j, m)
        return j / m * integ[i] - moment[i]

    mass = integ[m]
    f = [tilt(t) for t in ts]
    g = [second(4 * i - m) - second(4 * i - 2 * m) for i in range(m + 1)]
    curvature = [16 * (bump(4 * t - 1)[0] - bump(4 * t - 2)[0]) for t in ts]
    check(abs(mass - 0.75) < 1e-6 and max(g) < 1 and min(g) > -1e-10)
    return f, g, curvature, mass


def tune(steps, n, e):
    f, g, _, mass = grid(steps)
    # Subtract the common flat value analytically to resolve very weak waves.
    excess = 4 / n * simpson([sinh(e * y) ** 2 for y, _, _ in f])
    v = np.array(g)

    def cost(a):
        def rise(t):
            x = a * e * e * t
            return x * (2 - x) / (1 - x) ** 2

        return (2 * simpson(rise(v)) + (n - 2) * rise(mass)) / n

    lo, hi = 0.0, 1 / (16 + e * e)
    check(0 < excess < cost(hi))
    for _ in range(56):
        v0 = (hi + lo) / 2
        if cost(v0) > excess:
            hi = v0
        else:
            lo = v0
    a = (hi + lo) / 2
    return a, excess, abs(cost(a) - excess)


def profile(steps, n, e, a):
    f, g, u, _ = grid(steps)
    first = []
    for (_, d, h), y, r in zip(f, g, u, strict=True):
        w = (e * n * d) ** 2
        q = 1 + a * r / (1 - a * e * e * y)
        field = e * n * d * sqrt(q)
        k = e * n * n * h
        check(abs(field**2 - (w + a * e**2 * n * n * r / (1 - a * e * e * y))) < 1e-11 * (1 + w))
        first.append((w, -k, k, field**2))
    return first, [(z, q, p, h) for z, p, q, h in reversed(first)]


def rhs(y, x):
    """State b,b',u and (X,dX/du,twice null clock) per axis and launch."""
    b, v = y[:2]
    w = x[0]
    f = b * b
    out = [v, w * b, 1 / f]
    for axis in range(3):
        a = x[axis + 1] * f
        for j in range(3 + 9 * axis, 12 + 9 * axis, 3):
            p, q = y[j], y[j + 1]
            out.extend((q / f, -a * p, q * q / f - a * p * p))
    return out


def advance(y, x, h):
    return [v + h * l for v, l in zip(y, x, strict=True)]


def step(y, p, q, r, h):
    k1 = rhs(y, p)
    k2 = rhs(advance(y, k1, h / 2), q)
    k3 = rhs(advance(y, k2, h / 2), q)
    k4 = rhs(advance(y, k3, h), r)
    return [
        v + h * (a + 2 * b + 2 * c + d) / 6 for v, a, b, c, d in zip(y, k1, k2, k3, k4, strict=True)
    ]


def free(y, h):
    z = y[0] + y[1] * h
    dt = h / (y[0] * z)
    y[0] = z
    y[2] += dt
    for j in range(3, len(y), 3):
        y[j] += dt * y[j + 1]
        y[j + 2] += dt * y[j + 1] ** 2


LAUNCH = ((1.0, 0.0), (0.0, 1.0), (0.7, -0.35))


def integrate(steps, n, e, a, retain=False):
    left, right = profile(steps, n, e, a)
    y = [1.0, 0.0, 0.0] + [v for x, u in LAUNCH for v in (x, u, 0.0)] * 3
    path = []
    minimum = 1.0
    kmax = mmax = 0.0

    def sample(row):
        nonlocal minimum, kmax, mmax
        minimum = min(minimum, y[3], y[12], y[21])
        kmax = max(kmax, abs(row[1]) * y[0] ** 4)
        mmax = max(mmax, row[3] * y[0] ** 4)
        if retain:
            path.append((y[2], y[3], y[12], y[21], y[0] ** 4 * row[1], y[0] ** 4 * row[3]))

    for end, rows in enumerate((left, right)):
        if end:
            free(y, 1 - 2 / n)
        sample(rows[0])
        for i in range(0, 2 * steps, 2):
            y = step(y, rows[i], rows[i + 1], rows[i + 2], 1 / (n * steps))
            sample(rows[i + 2])
    alpha = 4 / y[2]
    mats = []
    clock = []
    for i in (3, 12, 21):
        A, C, _, B, D, _ = y[i : i + 6]
        mats.append((A, alpha * B, C / alpha, D))
        for j, (x, u) in enumerate(LAUNCH):
            z, w, v = y[i + 3 * j : i + 3 * j + 3]
            clock.append(abs(v - (z * w - x * u)) / alpha)
    return {
        "alpha": alpha,
        "b": y[0],
        "slope": y[1],
        "matrices": mats,
        "minimum": minimum,
        "clock": max(clock),
        "vacuum_peak": kmax / alpha**2,
        "em_peak": mmax / alpha**2,
        "path": [(t * alpha, x, v, z, p / alpha**2, q / alpha**2) for t, x, v, z, p, q in path],
    }


def compare(n, e, steps):
    a, excess, err = tune(steps, n, e)
    z = integrate(steps, n, e, a)
    m = 1 + excess
    c, b, v = z["alpha"], z["b"], z["slope"]
    expected = (1 / b, c * m / b, -v / c, b - v * m)
    error = max(abs(i - j) for mat in z["matrices"] for i, j in zip(mat, expected, strict=True))
    det = max(abs(q * t - r * s - 1) for q, r, s, t in z["matrices"])
    return z | {
        "a": a,
        "gain": excess,
        "mismatch": max(error, det, z["clock"]),
        "moment_error": err,
    }


def control():
    """Bound diagnostics generously above floating point noise for portable replay."""
    rows = []
    for n, e, steps, cap in (
        (37, 1, 8192, 1e-8),
        (37, 1 / 16, 1024, 2e-9),
        (37, 1 / 4096, 1024, 2e-11),
        (37, 1 / 65536, 1024, 2e-11),
        (24, 1, 2048, 6e-7),
        (8, 1, 2048, 5e-8),
        (8, 0.1, 1024, 2e-9),
        (8, 0.01, 1024, 3e-11),
    ):
        z = compare(n, e, steps)
        check(z["minimum"] > 0 and z["matrices"][0][2] < 0)
        check(z["mismatch"] < cap and z["moment_error"] < 5e-14 * z["gain"])
        rows.append(
            {
                "n": n,
                "epsilon": str(e),
                "steps_per_edge": steps,
                "within_budget": n > 34 + 2 * e * e,
                "mu": f"{z['a']:.10g}",
                "moment_minus_one": f"{z['gain']:.8g}",
                "sampled_min_parallel": f"{z['minimum']:.6g}",
                "sampled_peak_abs_K": f"{z['vacuum_peak']:.6g}",
                "sampled_peak_E_squared": f"{z['em_peak']:.6g}",
                "vacuum_x_matrix": [f"{v:.6g}" for v in z["matrices"][0]],
                "residual_below": str(cap),
            }
        )
    convergence = []
    prev = None
    for m in (512, 1024, 2048, 4096, 8192):
        z = compare(37, 1, m)
        err = z["mismatch"]
        check(0 < err < 2e-4)
        if prev is not None:
            check(13 < prev / err < 19)
        convergence.append({"steps_per_edge": m, "residual": f"{err:.2g}"})
        prev = err
    return {
        "method": "RK4 on two end regions, exact middle drift, Simpson quadrature and bisection",
        "residual": "Maximum absolute discrepancy across 3 physical transfer matrices against the optical formula, determinants against 1 and 9 twice-clock integrals against endpoint products.",
        "scope": "Floating point diagnostics, including four examples outside the sufficient budget. Sampled extrema do not bound the continuum.",
        "rows": rows,
        "refinement_n37_epsilon1": convergence,
    }
