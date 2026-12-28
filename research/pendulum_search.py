"""Optional numerical discovery. Pass only the chosen time split to the optimizer."""

import argparse
import json
import math
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize

from physics_cas.evolve_model import coupling
from physics_cas.hierarchy_fit import compile_rows
from physics_cas.mixing_cover import check

from .budget_inputs import GRAVITY, ROOT
from .predict_source import observations
from .tone_source import read, select

TARGET = 0.975
NAMES = ("single", "dualA", "dualB", "square", "double")
SOURCE = ROOT / "reports/exposure/zero.json"


def grid(table):
    times = []
    for _, l, h, a, b, _, _ in table:
        start, end = float(l - 58280), float(h - 58280)
        t = np.linspace(start, end, 1 + int(2 * (end - start))) if end - start > 3 else [start, end]
        times.extend((x, float(a), float(b)) for x in t)
    return np.array(times).T


def seed(data, w):
    t, a, b = data
    angle = t * (math.tau / w)
    z = np.stack([np.ones(len(t)), t / 1000, np.cos(angle), np.sin(angle)], axis=1)
    m = np.vstack([z, -z])
    r = linprog(
        [0, 0, 0, 0, -1],
        np.column_stack([m, np.ones(len(m))]),
        np.r_[b, -a],
        bounds=(None, None),
        method="highs",
    )
    check(r.success)
    return (r.fun, w, *r.x[:-1])


def starts(data):
    # A generous finite scan, with neighboring periods as additional
    # initial guesses for the local fit. This is not a completeness test.
    seeds = {i: seed(data, i / 4) for i in range(80, 640)}
    separated = []
    for s in sorted(seeds.values()):
        if all(abs(s[1] - k[1]) > 4 for k in separated):
            separated.append(s)
        if len(separated) >= 5:
            break
    extra = [seeds[i] for d in [-6, -3, 3, 6] if (i := int(separated[0][1] * 4) + d) in seeds]
    return separated + extra


def initial(shape, report):
    n = shape["dimension"]
    g = (n + 4) * (n + 1) // 2
    K = float(coupling(GRAVITY).lo) * 510998.95069**4 * g
    s = shape["spectrum"]
    c = sum(map(Q, s["modes"][0]["value"])) / 2
    P_times_period = math.tau * math.sqrt(
        float(Q(report["signal"])) / (K * sum(i * i for i in s["axis"]) * float(c))
    )
    return P_times_period, float(Q(report["energy"]))


def refine(data, law, start):
    t, a, b = data
    PT, E = law
    _, w, offset, drift, C, S = start
    size = math.hypot(C, S)
    radius = PT / w
    A = min(0.94 * math.sqrt(TARGET * E) * w / math.tau, max(0.19 * w / 63.6, size / 0.75 / radius))
    y = radius * math.asin(min(0.98, size / A / radius))
    p = np.array([offset, drift, w, C * A / size, S * A / size, y, -0.012, -2.0])
    scale = np.array([1, 1, 0.1, 0.01, 0.01, 5, 0.001, 1])

    def checks(q):
        l, h, period, x, v, y, u, m = p + q * scale
        P = PT / period
        X = x * np.cos(math.tau * t / period) + v * np.sin(math.tau * t / period)
        z = l + h * t / 1000 + P**2 * np.sin(X / P) * np.sin((y + t * u) / P)
        energy = (x * x + v * v) * (math.tau / period) ** 2 + u * u
        return np.r_[z - a - m, b - z - m, 10 * (TARGET - energy / E)]

    bounds = [(None, None)] * 8
    bounds[2] = (-20, 20)
    bounds[5] = (-radius / 4, radius / 4)
    bounds[6] = (-18, 30)
    z = minimize(
        lambda q: -q[-1],
        np.zeros(8),
        method="SLSQP",
        constraints=[{"type": "ineq", "fun": checks}],
        bounds=bounds,
        options={"ftol": 1e-9, "maxiter": 280},
    )
    if not np.all(np.isfinite(z.x)) or min(checks(z.x)) < -1e-6:
        return None
    return p + z.x * scale


def propose(table, cases, report):
    data = grid(table)
    seeds = starts(data)
    proposals = {}
    for k, shape in zip(NAMES, cases, strict=True):
        law = initial(shape, report)
        options = [v for s in seeds if (v := refine(data, law, s)) is not None]
        check(options)
        q = max(options, key=lambda t: t[-1])
        proposals[k] = {
            "pick": shape["id"],
            "period": f"{q[2]:.5f}",
            "initial": {
                "reference": 58280,
                "offset": f"{q[0]:.4f}",
                "drift": f"{q[1] / 1000:.8f}",
                "fast": [f"{x:.7f}" for x in q[3:5]],
                "slow": [f"{q[5]:.4f}", f"{q[6]:.8f}"],
            },
            "grid_margin": round(float(q[-1]), 5),
        }
    return {"training": len(table), "seeds": [s[1] for s in seeds], "cases": proposals}


def run(path):
    raw = select(read(path), multiple=1)
    report = json.loads(SOURCE.read_text())
    cases = [r for r in report["rows"] if r["status"] == "open"]
    check(len(cases) == 5)
    result = {}
    for n in (94, 102):
        table = compile_rows(observations(raw, "all", n))
        check(len(table) == n)
        if n == 94:
            check(all(row[-2] == "Sr1" and row[2] < 59000 for row in table))
        result[str(n)] = propose(table, cases, report)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("archive", type=Path)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    check(a.archive.resolve() != a.out.resolve() and a.out.suffix == ".json")
    a.out.parent.mkdir(exist_ok=True, parents=True)
    a.out.write_text(json.dumps(run(a.archive), indent=2, sort_keys=True) + "\n")
