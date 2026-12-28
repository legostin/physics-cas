"""Optional time integration with an independent Bessel expansion."""

from fractions import Fraction as Q

import numpy as np
from scipy.integrate import solve_ivp

from physics_cas import workflow
from physics_cas.evolve_model import compile_model
from physics_cas.mixing_bounds import rows
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave

from .anchor_controls import coefficients
from .evolve_numeric import spectrum
from .saddle_inputs import FLOW


def simulate(z, key, fraction):
    src = z["input"]["source"]["source"]
    trial = z["trials"][key]
    m = compile_model(src["potential"])
    g = trial["guard"]
    D, R = (float(Q(m.details[k])) for k in ("D", "response"))
    cap = float(m.budget.lo)
    P, W, c = spectrum(m)
    # Integrate the displacement in the original orientation about the
    # translated center. Resolve pi exactly in the parity of each mode.
    j = np.asarray(trial["shift"])
    signed = c * (-1.0) ** np.remainder(W @ j, 2)
    anchor = 2 * P * P * np.sum(c - signed)
    np.testing.assert_allclose(anchor, float(Q(trial["height"][0])), rtol=1e-12, atol=1e-32)
    flip = (-1.0) ** j
    K = (W.T * signed) @ W * flip[:, None] * flip
    np.testing.assert_allclose(
        [K[0, 0], K[0, 1], K[1, 1]],
        [float(Q(p[0])) for p in trial["matrix"]],
        rtol=8e-13,
        atol=1e-29,
    )
    F = W.T * signed

    def ode(_, state):
        return np.concatenate([state[2:], -P * (F @ np.sin((W @ state[:2]) / P))])

    a, b = map(Wave.load, z["common"]["endpoints"])
    s = float(Q(g["reference"]["tangent"]))
    U = np.array([[1, -s], [s, 1]]) / np.hypot(1, s)
    if g["swap"]:
        U = U[::-1]
    pp, qq = (
        (1 - fraction) * np.array([a.p, a.q], float) + fraction * np.array([b.p, b.q], float)
    ).T
    om = 2 * np.pi / np.asarray([a.slow, a.fast], float)
    init = np.r_[flip * (U @ pp), flip * (U @ (om * qq))]
    N = int(Q(z["common"]["horizon"]))
    obs = rows(z["input"]["data"])
    top = z["witness"]["plan"]["strongest"][0]
    times = np.array([float(obs[n].t) for n in top["rows"]])
    raw = []
    energy = 0
    err = np.zeros(2)
    for direction in (-1, 1):
        grid = np.unique(np.r_[np.arange(2 * N + 1) / 2, abs(times)])
        t = direction * grid
        result = solve_ivp(
            ode, [0, direction * N], init, t_eval=t, method="DOP853", rtol=1e-13, atol=1e-15
        )
        check(result.success)
        x = result.y[:2]
        y = x * flip[:, None]
        Y = U @ (pp[:, None] * np.cos(om[:, None] * t) + qq[:, None] * np.sin(om[:, None] * t))
        err = np.maximum(err, np.max(abs(y - Y), axis=1))
        energy = max(
            energy,
            np.max(
                np.sum(result.y[2:] ** 2, axis=0)
                + anchor
                + 4 * P * P * (signed @ np.sin(W @ x / (2 * P)) ** 2)
            ),
        )
        # Direct readouts on the original coordinates, including the phase.
        theta = x / P + np.pi * j[:, None]
        sn, cs = np.sin(theta), np.cos(theta)
        zvalue = P * P * sn[0] * sn[1]
        u = P * sn * cs[::-1]
        q, A, d, h = map(float, list(coefficients())[-1])
        grav = (d * D - h) / R * ((q * D - A) * np.sum(u**2, axis=0) + 2 * u[0] * u[1])
        raw.append(np.stack([t, zvalue, grav], axis=1))
        check(np.max(abs(zvalue - Y[0] * Y[1])) < float(Q(g["total_error"])))
    check(energy < float(Q(trial["energy_upper"])) <= cap)
    check(np.all(err < np.array([float(Q(x)) for x in g["axis_error"]])))
    data = np.concatenate(raw)
    vals = np.asarray([data[np.where(data[:, 0] == x)[0][0], 1:] for x in times])
    a, b, c = vals
    T = (times[1] - times[0]) / (times[2] - times[0])
    zz, gg = b - (1 - T) * a - T * c
    check(zz >= float(Q(top["gap"])))
    check(gg * trial["orientation"] * top["sign"] >= float(Q(top["minimum"])))
    return data[:, 1], zz, gg, energy / cap


def run(r):
    for k in ("highMinus", "highPlus", "upper"):
        z = r[k]
        for v in (0, 0.5, 1):
            a, b = (simulate(z, key, v) for key in z["witness"]["charts"])
            delta = np.max(abs(a[0] - b[0]))
            check(delta < float(Q(z["witness"]["difference"])))
            print(
                k,
                v,
                "max_clock_delta",
                f"{delta:.8g}",
                "contrasts_and_percent",
                *(f"{n:.9g}" for n in (*a[1:], *b[1:])),
                flush=True,
            )


if __name__ == "__main__":
    run(workflow.run(FLOW)["results"])
