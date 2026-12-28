"""Independent cross-check of the potential and transfer to free fall."""

import json
import tomllib
from fractions import Fraction as Q

from mpmath import mp

from physics_cas.evolve_gravity import eta
from physics_cas.mixing_cover import check
from physics_cas.mixing_wave import Wave

from .anchor_controls import coefficients
from .evolve_inputs import COMPARE, GRAVITY, NAMES, RESPONSE, ROOT
from .vacuum_audit import angles, hessian, nodes, rat


def independent(r):
    """Differentiate the original sum. Check fourth moments by Bessel modes."""
    cfg = r["input"]["potential"]["sector"]
    model = r["potential"]
    g = tuple(cfg["scheme"])
    pts = nodes(g)
    n = len(pts)
    D, q, h = map(Q, [cfg["D"], cfg["scale"], cfg["height_ev"]])
    lam = rat(q)
    a, b = 2 * lam**2 * (D - 1), -2 * lam**2 * (D + 1)
    tau = 2 * mp.pi
    c = 299792458
    ev = mp.mpf("1.602176634e-19")
    hc = c * mp.mpf("6.62607015e-34") / tau
    gamma = 2 * tau * rat(GRAVITY) * 86400**2 * ev / c**2 * (ev / hc) ** 3
    mu = gamma * rat(h) ** 4 * n * mp.exp(4 * lam**2) / lam**2
    L = model["first"]
    mult = mu * ((1 + abs(D)) * lam**2) ** L / mp.factorial(L)
    truth = hessian(g, D, q, L)
    for v, (lo, hi) in zip(truth, model["matrix"], strict=True):
        check(rat(lo) <= mult * v <= rat(hi))
    cutoff = 16
    ca, cb = ([mp.besseli(i, v) for i in range(cutoff + 1)] for v in (a, b))
    moments = [mp.mpf(0)] * 5
    entries = [mp.mpf(0)] * 3
    for i in range(-cutoff, cutoff + 1):
        for j in range(-cutoff, cutoff + 1):
            if not (i or j) or any((i * u + j * v) % n for u, v in pts):
                continue
            x, y = i + j, j - i
            coeff = mu * ca[abs(i)] * cb[abs(j)]
            check(coeff >= 0)
            for k in range(5):
                moments[k] += coeff * abs(x) ** k * abs(y) ** (4 - k)
            for k in range(3):
                entries[k] += coeff * x ** (2 - k) * y**k
    for v, e in zip(truth, entries, strict=True):
        check(abs(v * mult - e) < mp.mpf("1e-52"))
    for v, u in zip(moments, model["moments"], strict=True):
        check(v <= rat(u) and rat(u) - v < v * mp.mpf("1e-19"))


def cross_check(results):
    hessian.cache_clear()
    angles.cache_clear()
    try:
        with mp.workdps(105):
            for k in NAMES:
                independent(results[k])
    finally:
        hessian.cache_clear()
        angles.cache_clear()
    return {"digits": 105, "cases": len(NAMES), "bessel_cutoff": 16}


def gravity(results):
    meta = json.loads((ROOT / "reports/anchor/source.json").read_text())["mission"]
    q, a, d, h = list(coefficients())[-1]
    lower = -meta["lower_at_most"]
    limits = {}
    span = []
    for k in ("adam", "mecm"):
        table = tomllib.loads((ROOT / f"examples/anchor/{k}.toml").read_text())["segments"]
        check(len(table) == meta["segments"] == 19)
        limits[k] = min(Q(v[2]) * Q(meta["gain_min"]) for v in table.values())
        span.extend(Q(t) for v in table.values() for t in v[:2])
    plan = results["forecast"]["plan"]
    curves = {}
    for k in COMPARE:
        r = results[k]
        w = Wave.load(r["orbit"]["reference"])
        T = Q(r["input"]["horizon"])
        check(w.reference - T <= min(span) <= max(span) <= w.reference + T)
        D = Q(r["potential"]["D"])
        check(D in (-5, 5) and Q(r["potential"]["response"]) == RESPONSE)
        s, delta = q * D - a, d * D - h
        x, y = map(Q, r["orbit"]["tube"])
        cap = abs(delta) * (1 + abs(s)) * (x * x + y * y) / RESPONSE * 10 * Q("1.02")
        check(cap < min(lower, *limits.values()))
        intervals = [
            eta(r, t - Q(1, 2), t + Q(1, 2), s, delta, RESPONSE) for t in map(Q, plan["times"])
        ]
        check(all(0 < v.lo <= v.hi < cap for v in intervals))
        curves[k] = {"upper_mission": str(cap), "dates": [z.record() for z in intervals]}
    return {
        "segments": 19,
        "limits": {k: str(z) for k, z in limits.items()},
        "lower": -lower,
        "times": plan["times"],
        "trials": curves,
    }
