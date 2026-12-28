"""Optional DOP853 check using Bessel coefficients instead of Taylor walks."""

from fractions import Fraction as Q

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import iv

from physics_cas import workflow
from physics_cas.evolve_bounds import certify
from physics_cas.evolve_model import compile_model
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave

from .evolve_inputs import FLOW, NAMES
from .vacuum_audit import nodes


def spectrum(m):
    B = float(m.radius_sq) ** 0.5
    pts = nodes(m.details["scheme"])
    n = len(pts)
    p, q = [float(Q(m.details[k])) for k in ("D", "scale")]
    a, b = 2 * q * q * (p - 1), -2 * q * q * (p + 1)
    fac = (
        (2 * 6.67430e-11 * 86400**2 * 1.602176634e-19 / 299792458**2)
        * (1.602176634e-19 / (6.62607015e-34 * 299792458)) ** 3
        * (2 * np.pi) ** 4
    )
    mu = fac * n * float(Q(m.details["height_ev"])) ** 4 * np.exp(4 * q * q) / q**2
    modes = []
    for i in range(-16, 17):
        for j in range(-16, 17):
            if (i or j) and all((i * u + j * v) % n == 0 for u, v in pts):
                modes.append([i + j, j - i, mu * iv(abs(i), a) * iv(abs(j), b)])
    mat = np.asarray(modes)
    W = mat[:, :2]
    c = mat[:, 2]
    K = (W.T * c) @ W
    truth = np.array([float(v.lo) for v in m.matrix])
    np.testing.assert_allclose([K[0, 0], K[0, 1], K[1, 1]], truth, rtol=2e-13, atol=1e-28)
    return B, W, c


def direct(m, init, H=3600):
    run = certify(m, init, Q(H), Q("1/1000"))
    w = Wave.load(run["reference"])
    s = float(Q(run["reference"]["tangent"]))
    U = np.array([[1, -s], [s, 1]]) / np.hypot(1, s)
    if run["swap"]:
        U = U[::-1]
    pp, qq = np.array([w.p, w.q], float).T
    om = 2 * np.pi / np.array([w.slow, w.fast], float)
    B, W, c = spectrum(m)

    def fun(t, y):
        return np.r_[y[2:], -B * ((W.T * c) @ np.sin(W @ y[:2] / B))]

    y0 = np.r_[U @ pp, U @ (om * qq)]
    xm = zm = 0
    for sign in (1, -1):
        t = np.linspace(0, sign * H, 2 * H + 1)
        res = solve_ivp(fun, [0, sign * H], y0, t_eval=t, method="DOP853", rtol=2e-13, atol=5e-15)
        check(res.success)
        true = res.y[:2]
        h0 = U @ (pp[:, None] * np.cos(om[:, None] * t) + qq[:, None] * np.sin(om[:, None] * t))
        ztrue = B * B * np.prod(np.sin(true / B), axis=0)
        xm = max(xm, np.max(abs(h0 - true)))
        zm = max(zm, np.max(abs(ztrue - np.prod(h0, axis=0))))
    check(xm < float(Q(run["distance"])) and zm < float(Q(run["total_error"])))
    return xm, zm


if __name__ == "__main__":
    r = workflow.run(FLOW)["results"]
    for k in NAMES:
        z = r[k]["input"]
        x, y = direct(compile_model(z["potential"]), z["initial"], z["horizon"])
        print(k, f"state {x:.8g} signal {y:.8g}", flush=True)
