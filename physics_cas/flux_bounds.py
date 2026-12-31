"""A posteriori verification of local minima of the reference potential.

The numerical locator is optional. Everything after choosing a rational
centre uses interval jets and analytic bounds. No use of the numerical
solver's Hessian, stopping condition, cubature or energy in the proof.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, prod

from .box_jet import ONE, ZERO, Jet, axis, gram, ldl, pi, sqrt_hi
from .casimir_shells import check
from .flux_theta import evaluate
from .vacuum_series import Box

PERIODS = tuple(
    map(
        Q,
        ["1681871", "8275.79", "185.290139", "122.606849", "1243.45366", "93.222734", "196.476972"],
    )
)
D = Q("2.58348126682962e-17")
REF = prod(PERIODS)
UNIT = D * 8 * (2 * pi()) ** 8 * Q(10**36, REF)
RADIUS = Q(1, 10**10)
S = Q(1, 100)
N = 10


def logs(y):
    return (-S * y[0] - y[1] + y[2] + y[3] + 2 * y[4] + y[6], *y[1:7])


@dataclass(frozen=True)
class Data:
    energy: Jet
    error: Q
    casimir: Box
    third: Q
    wall: Q


@lru_cache(maxsize=64)
def data(flux, center, *, vary=False):
    """At fixed integer fluxes, or with two log controls for continuous matching.

    The extra coordinates scale x and G by exp(t) at fixed y. Their
    coefficients in the first and third log amplitudes have magnitude
    one and leave the norm of each log slope below six. The Casimir
    function is independent of both controls.
    """
    check(len(center) == N and all(isinstance(x, (Q, int)) for x in center))
    check(len(flux) == 3 and all(type(i) is int or (vary and isinstance(i, Q)) for i in flux))
    a, b, c = flux
    x, y, u, v, f, w, z = center[:7]
    check(min(x, y, u, v, f, w, z) > 0 and max(map(abs, center[7:])) <= Q(1, 50))
    axes = tuple(map(axis, range(N)))
    lx, ly, lu, lv, lf, lw, lz = local = logs(axes)
    dx, dy, dw = (center[j] + axes[j] * S for j in range(7, N))
    lengths = tuple(r * k.exp_zero() for r, k in zip(center[2:7], local[2:], strict=True))
    norm = REF / (D * prod(center[:7]))
    factor = norm * (-sum(local)).exp_zero()
    q = (2 * pi()) ** 3
    # Work with amplitudes rather than reciprocals of large products.
    aa = Q(4 * f, x * y) * (lf - lx - ly).exp_zero()
    g = (8 * q * Q(1, u * v * f * z)) * (-lu - lv - lf - lz).exp_zero()
    r1 = (q * Q(2 * a, 3 * x * v * w * z)) * (-lx - lv - lw - lz).exp_zero()
    r2 = (q * Q(2 * b, 3 * y * u * w * z)) * (-ly - lu - lw - lz).exp_zero()
    k = q * Q(1, x * y * f * z) * (-lx - ly - lf - lz).exp_zero()
    r3 = c * k
    if vary:
        r1 = r1 * axis(N).exp_zero()
        r3 = r3 * axis(N + 1).exp_zero()
    wall = q * Q(2, 3 * z * (x * u) ** 2) * (-lz - 2 * (lx + lu)).exp_zero()
    tree = factor * (
        wall
        + Q(1, 4)
        * (
            (aa - g) ** 2
            + g**2 * (dx**2 + dy**2 + dw**2)
            + (r1 - g * dw * dx) ** 2
            + (r2 + g * dw * dy) ** 2
            + (r3 - g * dx * dy) ** 2
        )
    )
    theta, mass, err = evaluate(lengths, dw, factor)

    # Absolute coefficients of the expanded tree. Every log slope has
    # Euclidean norm ≤ 17 and the product has ≤ 4 linear shear factors.
    def mag(j):
        return j.value.box().absolute().hi

    ell = mag(g)
    absolute = norm * (
        mag(wall)
        + Q(1, 4)
        * ((mag(aa) + ell) ** 2 + 3 * ell**2 + sum((mag(r) + ell) ** 2 for r in (r1, r2, r3)))
    )
    third = absolute * 18**3 / (1 - 18 * RADIUS) + 20000 * mass / (1 - 22 * RADIUS)
    # Coefficient of b^2 times 2, plus a nonnegative quartic. Linear
    # and mixed b derivatives vanish at b=0. Drop the positive r3 term
    # only after bounding the entire signed third amplitude from below.
    rho = 1 - 6 * RADIUS
    sh = [abs(t) + S * RADIUS for t in center[7:9]]
    check(r3.value.box().lo * rho > ell * prod(sh) / rho)
    kmin = k.value.box().lo * rho
    lower = (
        norm
        * (1 - 5 * RADIUS)
        * (
            q.box().lo * 64 / (z * (x * y) ** 2) * (1 - 9 * RADIUS)
            + 16 * kmin * (r3.value.box().lo * rho - ell * prod(sh) / rho)
        )
    )
    finite = theta.value.box()
    return Data(tree - theta, err, Box(finite.lo - err, mass), third, lower)


def upper(q, digits):
    grid = 10**digits
    return Q(ceil(q * grid), grid)


def emit(box, n=15):
    d = 10**n
    return [str(Q(floor(box.lo * d), d)), str(Q(ceil(box.hi * d), d))]


def solve(a, b):
    """Rational elimination. Used only to refine the candidate."""
    n = len(b)
    rows = [r + [t] for r, t in zip(a, b, strict=True)]
    for i in range(n):
        k = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[k] = rows[k], rows[i]
        p = rows[i][i]
        check(p != 0)
        rows[i] = [v / p for v in rows[i]]
        for j in range(n):
            if i != j:
                t = rows[j][i]
                rows[j] = [v - t * w for v, w in zip(rows[j], rows[i], strict=True)]
    return [r[-1] for r in rows]


def refine(flux, center):
    e = data(flux, center).energy

    def mid(v):
        return Q(round(Q(v.lo + v.hi, 2 * ONE) * 10**22), 10**22)

    mat = [[mid(e.hess.get((min(i, j), max(i, j)), ZERO)) for j in range(N)] for i in range(N)]
    correction = solve(mat, [-mid(e.grad.get(i, ZERO)) for i in range(N)])
    lengths = [(1 + d) * x for d, x in zip(logs(correction), center[:7], strict=True)]
    shifts = [center[j] + S * correction[j] for j in range(7, N)]
    return tuple(Q(round(u * 10**18), 10**18) for u in lengths + shifts)


def locate(flux):
    """Search in doubles, snap to a coarse grid, refine in rational arithmetic."""
    from functools import partial

    from . import barrier_model as m
    from .stationary import Family

    family = Family(partial(m.pieces, flux=flux, order=64), m.VOLUME)
    y = family.at(m.MINIMUM, [0.0, 0.0], 0).y
    lengths, shifts = m.physical(y)
    powers = (3, 5, 7, 7, 6, 7, 7, 14, 14, 13)
    center = tuple(
        Q(round(float(u) * 10**d), 10**d) for u, d in zip((*lengths, *shifts), powers, strict=True)
    )
    return refine(flux, center)


def certify(flux, center):
    bounds = data(flux, center)
    e = bounds.energy
    res = upper(
        sqrt_hi(
            sum((e.grad.get(i, ZERO).box().absolute().hi + bounds.error) ** 2 for i in range(N))
        ),
        23,
    )
    err = upper(bounds.error, 24)
    third = ceil(bounds.third)
    margin = Q(1, 5)
    pivots = ldl(e.hess, N, margin, err)
    lower = margin - third * RADIUS
    check(
        lower > 0 and res < lower * RADIUS / 2 and bounds.wall > 0,
        "Не удалось изолировать минимум в выбранном шаре",
    )
    center_value = e.value.box()
    raw = Box(center_value.lo - err - res**2 / (2 * lower), center_value.hi + err)
    energy = raw * UNIT.box()
    # The positive Casimir magnitude varies at logarithmic speed at most 22.
    cas = Box(bounds.casimir.lo * (1 - 22 * RADIUS), bounds.casimir.hi / (1 - 22 * RADIUS))
    relative = raw * Box(1 / cas.hi, 1 / cas.lo)
    return {
        "flux": list(flux),
        "center": list(map(str, center)),
        "energy": emit(energy, 14),
        "ppm": emit(relative.scale(10**6), 11),
        "casimir": emit(cas * UNIT.box(), 7),
        "proof": {
            "radius": str(RADIUS),
            "third": third,
            "gradient": str(res),
            "jet_error": str(err),
            "center_floor": str(margin),
            "gram": gram(e.hess, N, margin, err),
            "ldl": [str(Q(floor(p.box().lo * 10**7), 10**7)) for p in pivots],
            "hessian_floor": str(lower),
            "wall_floor": str(Q(floor(bounds.wall * 10**8), 10**8)),
            "position_error": str(upper(res / lower, 22)),
        },
    }
