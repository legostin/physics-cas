"""Direct high-precision subtraction at unit coefficients.

Use the original log lengths and shears, a separate Mellin quadrature,
and explicit scalar first derivatives. A double-precision inverse Hessian
is used only as a preconditioner. The residuals are reevaluated here.
"""

from functools import lru_cache

import mpmath
import numpy as np

from physics_cas import barrier_model as model
from physics_cas.stationary import Family, require

mp = mpmath.mp.clone()
mp.dps = 65
R = mp.mpf
Q = (2 * mp.pi) ** 3
REF = tuple(R(str(a)) for a in model.PERIODS)
D = R(str(model.D))
NORM = 64 * (2 * mp.pi) ** 8 / mp.pi ** R("5.5")


@lru_cache(maxsize=3)
def rule(order=74):
    # Lower split frequency and different node count from the double solver.
    nodes, weights = mp.gauss_quadrature(order, "legendre")
    t0 = mp.pi / 256**2
    for_dual = []
    for dual in (False, True):
        for u, h in zip(nodes, weights, strict=True):
            t = t0 * mp.exp(R("3.5") * (u + (-1 if dual else 1)))
            weight = R("3.5") * h * t ** R("5.5")
            for_dual.append(
                (
                    dual,
                    t,
                    mp.pi**2 / t if dual else t,
                    weight * ((mp.pi / t) ** R("2.5") if dual else 1),
                )
            )
    return for_dual, t0 * mp.exp(-7)


def base(x, bulk, flux=(1, 1, 79966)):
    a1, a2, effective = flux
    X, Y, U, V, F, W, Z = [k * mp.exp(a) for k, a in zip(REF, x[:7], strict=True)]
    dx, dy, dw = x[7:]
    g = 8 * Q / (U * V * F * Z)
    a = 4 * F / (X * Y)
    value = (
        (a - g) ** 2
        + g**2 * (dx * dx + dy * dy + dw * dw)
        + (2 * a1 * Q / (3 * X * V * W * Z) - g * dx * dw) ** 2
        + (2 * a2 * Q / (3 * Y * U * W * Z) + g * dy * dw) ** 2
        + (effective * Q / (X * Y * F * Z) - g * dx * dy) ** 2
    ) / 4
    bulk_term = (11 * a**4 / 4) ** 2 / (4 * (R(3) / 4) ** 6)
    return value + 2 * Q / (3 * Z * (X * U) ** 2) + bulk * bulk_term


def axis(b, dual):
    total = grad = R(0)
    for k in range(30):
        q = b * (k * k if dual else (2 * k + 1) ** 2 / R(4))
        if q > 150:
            break
        w = ((1 if k == 0 else 2) * (-1) ** k if dual else 2) * mp.exp(-q)
        total += w
        grad += w * (2 * q - 1 if dual else -2 * q)
    return total, grad


def normal(b, dual, t, Z, wall):
    # Add the two signed contributions before multiplying by the other factors.
    total = grad = R(0)
    for k in range(30):
        q = b * (k * k if dual else (2 * k + 1) ** 2 / R(4))
        if q > 150:
            break
        w = ((1 if k == 0 else 2) * (-1) ** k if dual else 2) * mp.exp(-q)
        g = 2 * q - 1 if dual else -2 * q
        total -= w
        grad -= g * w
        if wall:
            h = w * 4 * wall * 128 / (Z * t)
            if dual:
                corr = h * (2 * mp.pi * k / Z) ** 8
                total += corr
                grad += (g - 9) * corr
            else:
                # Hermite recurrence, differentiated by H'_n=2n H_(n-1).
                s = mp.sqrt(q)
                v, u = R(1), 2 * s
                for n in range(1, 8):
                    v, u = u, 2 * s * u - 2 * n * v
                total += h * t**4 * u
                grad += h * t**4 * ((g - 1) * u + 16 * s * v)
    return total, grad


def tilted(k, dual, F, W, d):
    # Gaussian ellipse, enumerate rows and discard only beyond exp(-150).
    total = df = dw = dd = R(0)
    r = mp.sqrt(150 / k)
    inv = F if dual else 1 / W
    for i in range(int(r * inv) + 2):
        a = R(i) if dual else R(i) + R(".5")
        fixed = a / F if dual else a * W
        if k * fixed**2 > 150:
            continue
        shift = -5 * a / 6 + d * W * fixed if dual else 5 * a / 6 - R(".5") - d * fixed / F
        span = r * W if dual else r / F
        for j in range(int(mp.ceil(shift - span)), int(mp.floor(shift + span)) + 1):
            if dual:
                v = (j + 5 * a / 6) / W
                z = v - d * fixed
                slopes = (2 * k * fixed * (fixed - d * z) - 1, 2 * k * v * z - 1, 2 * k * fixed * z)
                sign = (1 if i == 0 else 2) * (-1) ** (i + j)
            else:
                v = (j + R(".5") - 5 * a / 6) * F
                z = v + d * fixed
                slopes = (-2 * k * v * z, -2 * k * fixed * (fixed + d * z), -2 * k * fixed * z)
                sign = 2
            q = k * (fixed**2 + z**2)
            if q > 150:
                continue
            e = sign * mp.exp(-q)
            total += e
            df += e * slopes[0]
            dw += e * slopes[1]
            dd += e * slopes[2]
    return total, df, dw, dd


def potential(x, bulk, wall, flux=(1, 1, 79966), *, order=74):
    data, minimum = rule(order)
    U, V, F, W, Z = [k * mp.exp(a) for k, a in zip(REF[2:], x[2:7], strict=True)]
    det = U * V * F * W * Z
    value = -(mp.pi ** R("2.5")) * minimum**3 / (3 * det)
    gi = [-value] * 5 + [R(0)]
    for dual, t, k, weight in data:
        unit = weight / det if dual else weight
        exponent = -2 if dual else 2
        a, da = axis(k * U**exponent, dual)
        b, db = axis(k * V**exponent, dual)
        c, dc = normal(k * Z**exponent, dual, t, Z, wall)
        g, df, dw, dd = tilted(k, dual, F, W, x[9])
        value += unit * a * b * c * g
        for i, q in enumerate(
            (
                da * b * c * g,
                a * db * c * g,
                a * b * c * df,
                a * b * c * dw,
                a * b * dc * g,
                a * b * c * dd,
            )
        ):
            gi[i] += unit * q
    value = base(x, bulk, flux) + NORM * value
    grad = []
    for i in range(10):
        trial = list(x)
        trial[i] += mp.j * R("1e-31")
        grad.append(mp.im(base(trial, bulk, flux)) * R("1e31") - (value if i < 7 else 0))
    for i, d in zip((2, 3, 4, 5, 6, 9), gi, strict=True):
        grad[i] += NORM * d
    scale = mp.exp(-sum(x[:7])) / D
    return scale * value, [scale * g for g in grad]


def coordinates(y):
    l, s = model.fields(y)
    return np.array((*l, *s))


def high_precision():
    family = Family(model.pieces, model.VOLUME)
    identity = np.eye(10)
    jac = np.array([coordinates(h) - coordinates(np.zeros(10)) for h in identity]).T
    energy = {}
    for wall in (0, 1):
        for i, guess in enumerate((model.MINIMUM, model.saddle_guess())):
            p = family.at(guess, [0.0, wall / 1e4], i)
            pre = jac @ np.linalg.solve(p.energy.hess, jac.T)
            x = list(map(R, coordinates(p.y)))
            for bulk in (0, 1):
                # At unit bulk strength the displacement can be smaller than 10^-30.
                for _ in range(4):
                    value, g = potential(x, bulk, wall)
                    err = max(map(abs, g))
                    if err < R("1e-40"):
                        break
                    h = pre @ np.array(g, dtype=float)
                    x = [v - R(q) for v, q in zip(x, h, strict=True)]
                require(err < R("1e-39"), "Большая невязка при высокой точности")
                energy[bulk, wall, i] = value

    def gap(b, w):
        return energy[b, w, 1] - energy[b, w, 0]

    norm = gap(0, 0)
    return {
        "barrier": mp.nstr(norm, 20),
        "relative_bulk": mp.nstr((gap(1, 0) - norm) / norm, 16),
        "relative_wall": mp.nstr((gap(0, 1) - norm) / norm, 16),
        "relative_interaction": mp.nstr((gap(1, 1) - gap(1, 0) - gap(0, 1) + norm) / norm, 16),
        "residual_below": "1e-39",
        "digits": mp.dps,
    }
