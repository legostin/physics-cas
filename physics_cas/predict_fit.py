"""Search near a failed exclusion. Only the independent interval pass accepts a witness."""

import argparse
import json
import math
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from . import lab, predict
from .levels_models import number
from .mixing_bounds import limits
from .mixing_cover import check
from .predict_cover import setup
from .predict_witness import windows


def fit(spec, hint, *, steps=350, retries=6, slack="0.002", usage="0.999993"):
    """Local constrained optimization from a pair of frequencies and an angular sector.

    The hint only sets initial values and search bounds. Changes of phase and
    drift are allowed. The source has one common calibration in this search.
    """
    import numpy as np
    from scipy.optimize import minimize

    check(not {"certificate", "witness"} & spec.keys() and isinstance(hint, dict))
    p, _, _ = setup(spec)
    check(type(steps) is int and 1 <= steps <= 3000 and type(retries) is int and 1 <= retries <= 12)
    T, _ = limits(spec["source"]["law"])
    slow, fast = (number(hint[k]) for k in ("slow", "fast"))
    check(slow >= fast > 0 and T >= fast and p.energy > 0)
    diagonal = hint["diagonal"]
    check(isinstance(diagonal, list) and len(diagonal) == 2)
    lo, hi = map(number, diagonal)
    check(-1 <= lo <= hi <= 1)
    share, margin = number(usage), number(slack)
    check(0 < share < 1 and margin > 0)
    E = float(p.energy * share)
    ms = float((lo + hi) / 2)
    guess = float(min(T, slow))
    period = float(fast)
    data = windows(spec)
    source, _ = data[0]
    origin = round(source[0].t / T) * T
    records = []
    variable = 0
    for j, (rows, mode) in enumerate(data):
        for r in rows:
            t, d = float(r.t - origin), float(r.width)
            times = [t]
            move = False
            if d and mode == "all":
                times.extend([t - d, t + d, t - d / 2, t + d / 2])
            if d and mode == "some":
                variable += 1
                move = True
            for h in times:
                records.append((j, h, d if move else 0, r.side, float(r.y)))
    channel, t0, radii, sign, y = np.array(records).T
    move = radii > 0
    base = channel == 0
    span = max(1.0, np.ptp(y[base]), np.ptp(y[~base]))
    velocity = float(p.energy * T) / math.tau
    scale = np.r_[float(T), period, 0.4, 0.5, 0.5, 0.4, velocity / 2, span, span, np.ones(variable)]
    bounds = [
        (guess * 0.5, float(T)),
        (0.5 * period, min(1.5 * period, float(T))),
        (0.001, 0.999),
        (-math.tau, math.tau),
        (-math.tau, math.tau),
        (-1.0, 1.0),
        (-velocity, velocity),
        (-np.inf, np.inf),
        (-np.inf, np.inf),
    ] + [(-1, 1)] * variable
    bounds = np.array(bounds) / scale[:, None]

    def quantities(x):
        slow, fast, part = x[:3]
        amplitudes = (
            math.sqrt(E * part) * slow / math.tau,
            math.sqrt(E * (1 - part)) * fast / math.tau,
        )
        return amplitudes

    def field(x, t):
        slow, fast, _, a, b, m = x[:6]
        r, s = quantities(x)
        u = r * np.cos(math.tau * t / slow + a)
        v = s * np.cos(math.tau * t / fast + b)
        return m * (u * u - v * v) / 2 + math.sqrt(max(0.0, 1 - m * m)) * u * v

    def constraints(w):
        x = w * scale
        t = t0.copy()
        t[move] += x[9:] * radii[move]
        f = field(x, t) + np.where(base, x[6] * t + x[7], x[8])
        return np.r_[sign * (f - y) - float(margin), x[0] - x[1]]

    def dec(q):
        return f"{q:.11f}"

    def pair(length, phase):
        return [dec(length * math.cos(phase)), dec(-length * math.sin(phase))]

    def witness(x):
        s, f, _, a, b, m, d = x[:7]
        A, B = quantities(x)
        shape = {
            "reference": str(origin),
            "slow": dec(s),
            "fast": dec(f),
            "p": pair(A, a),
            "q": pair(B, b),
            "drift": dec(d),
            "tangent": dec(m / (1 + math.sqrt(max(0.0, 1 - m * m)))),
        }
        return {"witness": {"shape": shape, "tolerance": str(min(Q(1, 10000), margin / 4))}}

    candidates = []
    for index in range(retries):
        a, b = (
            (-0.25, 0.0)
            if index == 0
            else (
                math.pi * (index * 0.61803398875 % 1 - 0.5),
                math.pi * (index * 0.41421356237 % 1 - 0.5),
            )
        )
        x = np.r_[guess, period, 0.5, a, b, ms, 0.0, 0.0, 0.0, np.zeros(variable)]
        residual = y - field(x, t0)
        x[6:8] = np.linalg.lstsq(
            np.column_stack([t0[base], np.ones(base.sum())]), residual[base], rcond=None
        )[0]
        x[8] = np.median(residual[~base])
        result = minimize(
            lambda w: w[0],
            x / scale,
            method="SLSQP",
            bounds=bounds,
            constraints={"type": "ineq", "fun": constraints},
            options={"maxiter": steps, "ftol": 1.0e-11},
        )
        if not np.isfinite(result.x).all() or min(constraints(result.x)) < -float(margin):
            continue
        item = witness(result.x * scale)
        if predict.study(spec | item)["status"] == "counterexample":
            candidates.append(item)
    return min(candidates, key=lambda v: Q(v["witness"]["shape"]["slow"]), default=None)


def encode(extra):
    w = extra["witness"]
    doc = "[witness]\ntolerance = " + json.dumps(w["tolerance"]) + "\n\n[witness.shape]\n"
    doc += "".join(f"{k} = {json.dumps(v)}\n" for k, v in w["shape"].items())
    check(tomllib.loads(doc) == extra)
    return doc


def main():
    p = argparse.ArgumentParser(description="Поиск примера в оставшейся области частот")
    p.add_argument("model", type=Path)
    p.add_argument("hint", type=Path)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--steps", type=int, default=350)
    p.add_argument("--retries", type=int, default=6)
    p.add_argument("--slack", default="0.002")
    p.add_argument("--usage", default="0.999993")
    a = p.parse_args()
    if a.output.suffix != ".toml" or a.output.resolve() in (a.model.resolve(), a.hint.resolve()):
        p.error("Укажите отдельный выходной файл .toml")
    try:
        d = tomllib.loads(a.model.read_text())
        extra = fit(
            d,
            json.loads(a.hint.read_text()),
            steps=a.steps,
            retries=a.retries,
            slack=a.slack,
            usage=a.usage,
        )
        if extra is None:
            print("UNRESOLVED")
            return
        lab.write_file(a.output, encode(extra))
        print("COUNTEREXAMPLE", extra["witness"]["shape"]["slow"])
    except (ArithmeticError, ValueError, KeyError, OSError, ImportError) as err:
        p.error(str(err))


if __name__ == "__main__":
    main()
