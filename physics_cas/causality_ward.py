"""Exact angular trial from a constitutive jet on an aligned radial branch."""

from itertools import combinations

import sympy as sp

from .causality_cone import generator
from .causality_symbol import check, names, pairing, strings


def aligned(sys, p, beta):
    order = names(sys.dim, sys.fields)
    out = sp.zeros(len(order), 1)
    for i, k in enumerate(sys.fields):
        out[order.index(k + "1")] = p[i]
        out[order.index(k + "23")] = beta[i]
    return out


def trial(sys, point, gradient):
    """Set u=1 locally. Assume b=u beta, D=u d, and solve for the tangent de/du."""
    check(sys.dim >= 3 and sys.kinetic, "Радиальной пробе нужны как минимум три оси и K > 0")
    order = names(sys.dim, sys.fields)

    def indices(suffix):
        return [order.index(k + suffix) for k in sys.fields]

    i, j = indices("1"), indices("23")
    p, beta = point[i, :], point[j, :]
    d, h = gradient[i, :], -gradient[j, :]
    check(
        point == aligned(sys, p, beta) and gradient == aligned(sys, d, -h),
        "Несовместимый радиальный фон",
    )
    H = sys.hessian
    for a, b in combinations(range(sys.dim + 1), 2):
        T = generator(sys.dim, sys.m, a, b)
        check(
            gradient.dot(T * point) == 0 and (H * T * point + T.T * gradient).is_zero_matrix,
            "Не выполнено тождество Лоренца для данных в точке",
        )
    q = H.extract(i, i).inv() * (d - H.extract(i, j) * beta)
    x = aligned(sys, q, beta)
    dx = H * x
    hprime = -dx[j, :]
    check(dx == aligned(sys, d, -hprime))
    slope = (p - q).dot(d) + beta.dot(h - hprime)
    transverse = H.extract(indices("2"), indices("2"))
    cost = pairing(q - p, transverse)
    check(cost >= 0 and (cost == 0) == (p == q))
    amp = sp.zeros(sys.size, 1)
    for k, l in enumerate(indices("3")):
        amp[i[k]], amp[l] = q[k], beta[k]
    n = sp.eye(sys.dim)[:, 1]
    value = pairing(amp, sys.temporal(n, 1))
    check(value == slope - cost)
    # Verify the entire scaled trial polynomial before specializing the speed.
    speed = sp.Symbol("v")
    scaled = amp.copy()
    for k in indices("3"):
        scaled[k] *= speed
    flux = p.dot(d) + beta.dot(h)
    check(flux == pairing(p, transverse) + pairing(beta, H.extract(indices("3"), indices("3"))))
    check(flux - slope == pairing(q, H.extract(i, i)) - pairing(beta, H.extract(j, j)))
    z = speed**2
    prediction = z * ((z - 1) * flux + slope) - pairing(z * p - q, transverse)
    check(sp.expand(pairing(scaled, sys.temporal(n, speed)) - prediction) == 0)
    return {
        "p": strings(p),
        "beta": strings(beta),
        "d": strings(d),
        "h": strings(h),
        "q": strings(q),
        "flux": str(flux),
        "scaled_trial": str(sp.factor(prediction)),
        "slope": str(slope),
        "cost": str(cost),
        "angular": {"amplitude": strings(amp), "normal": strings(n), "value": str(value)},
    }
