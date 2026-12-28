"""Optional discovery search. Floating proposals always need a fresh interval test."""

import argparse
import json
import math
from decimal import Decimal
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from mpmath import mp
from scipy.optimize import linprog, minimize

from physics_cas import evolve, vacuum
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.predict_witness import windows

from .anchor_inputs import RESPONSE, UNIT_DOWN
from .evolve_inputs import GRAVITY, clocks
from .evolve_source import assess
from .predict_inputs import REFERENCE, ROOT, load
from .predict_source import observations
from .tone_source import read, select
from .vacuum_audit import hessian

E = float(UNIT_DOWN * RESPONSE / 100)


def band(src, gate):
    def key(t, w):
        if w > 0:
            return list(np.linspace(float(t - w), float(t + w), max(3, int(2 * w / 1.25) + 2)))
        return [t]

    z = []
    for t, l, h, y, b, _, _ in src:
        for b0, s in ((y, 1), (b, -1)):
            for tt in key(t - REFERENCE, (h - l) / 2):
                z.append([1, tt, b0 - 520, s])
    for row in windows(
        load("fast_base") | {"target": load("fast_base")["target"] | {"gate": str(gate)}}
    )[1][0]:
        for tt in key(row.t, row.width):
            z.append([0, tt, row.y - 550, row.side])
    return np.asarray(z, dtype=float).T


def seed(z, f):
    g, t, y, s = z
    b = -s * y
    a = np.array([g, 1 - g, g * t / 1000, 0 * g, 0 * g, s]).T * (-s[:, None])
    ang = t * (math.tau * f)
    a[:, 3] = -np.cos(ang) * s
    a[:, 4] = -np.sin(ang) * s
    res = linprog([0] * 5 + [1], A_ub=a, b_ub=b, bounds=[(None, None)] * 6, method="highs-ds")
    if not res.success:
        raise ValueError(res.message)
    return [res.fun, *res.x[:5]]


def fit(z, R, m, F0, usage):
    g, t, y, s = z
    E0 = E * usage
    margin, b, c, d, x, v = seed(z, 1 / F0)
    init = [F0, 85, -0.009, x / 85, v / 85, b, c, d, margin + 1]
    n = math.sqrt(1 - m * m)

    def facts(w):
        F, A, V, U, W, b, c, d, _f = w
        f2 = math.tau / F
        f1 = f2 / R
        xc = np.cos(t * f1)
        xs = np.sin(t * f1)
        yc = np.cos(t * f2)
        ys = np.sin(t * f2)
        x = A * xc + V / f1 * xs
        y1 = U * yc + W * ys
        zvalue = m / 2 * (x * x - y1 * y1) + n * x * y1
        val = zvalue + g * (d * t / 1000 + b) + (1 - g) * c
        en = (A * f1) ** 2 + V**2 + (U * U + W * W) * f2**2
        return val, en

    scale = np.array([0.3, 90, 0.015, 0.2, 0.2, 15, 20, 5, 1])

    def fun(v):
        val, en = facts(v * scale)
        return np.r_[s * (val - y) + v[-1], 100 * (1 - en / E0)]

    def obj(v):
        return v[-1]

    bounds = (
        np.array(
            [
                [F0 * 0.96, F0 * 1.04],
                [2, 1200],
                [-0.0285, 0.0285],
                [-0.5, 0.5],
                [-0.5, 0.5],
                [-100, 120],
                [-160, 160],
                [-60, 80],
                [-10, 200],
            ]
        )
        / scale[:, None]
    )
    res = minimize(
        obj,
        np.asarray(init) / scale,
        method="SLSQP",
        bounds=bounds,
        constraints={"type": "ineq", "fun": fun},
        options={"ftol": 1e-10, "maxiter": 280},
    )
    p = res.x * scale
    d, e = facts(p)
    return [float(np.max((y - d) * s)), float(e / E), *map(float, p[:-1])]


def calibrate(
    f,
    d=-5,
    L="200000000",
):
    with mp.workdps(105):
        mpf = mp.mpf
        tau = 2 * mp.pi
        E0 = (
            mpf(".4e9")
            * (mpf("6.62607015e-34") * 299792458 * 100 / mpf("1.602176634e-19") / tau) ** 3
        )
        fac = (
            4
            * tau
            * mpf("6.67430e-11")
            * mpf(".4e15")
            * mpf("1.602176634e-19")
            * 86400**2
            / 299792458**2
        )
        g = (10, 1, 4) if d < 0 else (5, 2, 2)
        lam = "0.000067"
        for k in range(7):
            a, b, c = hessian(g, Q(d), Q(lam), 4)
            gap = mp.sqrt((a - c) ** 2 + 4 * b * b)
            R = (a + c + gap) / 2 / mp.sqrt(a * c - b * b)
            m = -2 * b / gap
            # matrix in [slow,fast] coordinates by swapping if a>c, then U rotation
            tangent = m / (1 + mp.sqrt(1 - m * m))
            mult = (
                fac
                * mpf(L) ** 4
                * 10
                * (abs(d) + 1) ** 4
                * mp.exp(4 * mpf(lam) ** 2)
                / (2 * E0 * 24)
            )
            F = tau / mp.sqrt(mult * mpf(lam) ** 6 * (a + c + gap) / 2)
            if k < 6:
                lam = mp.nstr(mpf(lam) * (F / mpf(str(f))) ** (mpf(1) / 3), 16)
        return (lam, mp.nstr(F, 16), mp.nstr(R * F, 16), mp.nstr(tangent, 16), float(R), float(m))


def make(orig, guess, gate, use, L):
    D = -5
    _, _, _, _, r, m = calibrate(guess, D, L)
    z = band(orig, gate)
    top = fit(z, r, m, guess, usage=use)
    _, _, F0, A, V, U, W, b, _, d = top
    lam, _, slow, _, _, _ = calibrate(F0, D, L)
    row = {
        "reference": 58280,
        "offset": round(520 + b, 7),
        "drift": round(d / 1000, 10),
        "p": [round(A, 8), round(V * float(slow) / math.tau, 8)],
        "q": [round(U, 9), round(W, 9)],
    }
    row = {
        k: str(v) if not isinstance(v, list) else [format(Decimal(str(x)), "f") for x in v]
        for k, v in row.items()
    }
    return lam, row


SEARCH = {"base": (63.7, 1.55, 0.92, 200000000), "edge": (63.55, 1.8, 0.989, 2700000)}


def search(raw, key):
    orig = compile_rows(observations(raw, "all", 102))
    lam, row = make(orig, *SEARCH[key])
    seed = json.loads((ROOT / "reports/vacuum/scan.json").read_text())
    row["reference"] = REFERENCE
    spec = {
        "sector": {
            "height_ev": SEARCH[key][-1],
            "scale": format(Decimal(lam), "f"),
            "G": str(GRAVITY),
            "response": str(RESPONSE),
            "D": -5,
            "scheme": [10, 1, 4],
        },
        "initial": row,
        "horizon": 3600,
        "padding": "1/1000",
    }
    report = evolve.generate(vacuum.audit(seed), spec)
    extra = evolve.observe(report, clocks("mixPPP"))
    result = assess(orig, report)
    return {"proposal": spec, "checked": extra["status"], "source": result}


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("seed", choices=list(SEARCH))
    args = p.parse_args()
    print(json.dumps(search(select(read(args.archive), multiple=1), args.seed), indent=2))
