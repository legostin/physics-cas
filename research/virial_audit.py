"""Independent checks by differentiating the original exponential, without Fourier walks."""

from fractions import Fraction as Q
from itertools import product

from mpmath import mp

from physics_cas.mixing_bounds import rows
from physics_cas.mixing_cover import check

from .anchor_controls import coefficients
from .vacuum_audit import nodes, rat
from .virial_inputs import ENERGY


def samples(z):
    src = z["input"]["sector"]
    g = z["guard"]
    scheme = src["scheme"]
    phases = [
        (2 * mp.pi * x / len(pts), 2 * mp.pi * y / len(pts))
        for pts in [nodes(scheme)]
        for x, y in pts
    ]
    u = mp.mpf("1.602176634e-19")
    c = mp.mpf(299792458)
    factor = (
        4
        * mp.pi
        * rat(src["G"])
        * 86400**2
        * u
        / c**2
        * (2 * mp.pi * u / (mp.mpf("6.62607015e-34") * c)) ** 3
    )
    E, M = rat(g["energy"]), rat(g["curvature"])
    B, C = map(rat, g["well"]["limits"])
    low, high = map(rat, (src["scale"], z["input"]["upper"]))
    minimum = rat(src["height_ev"])
    peak = mp.mpf(0)
    states = walls = 0
    for k, D, h in product(range(5), (5, mp.mpf("6.375"), 7), (1, 3)):
        D *= z["direction"]
        lam = low * (high / low) ** (mp.mpf(k) / 4)
        H = h * minimum * (low / lam) ** (mp.mpf(3) / 2)
        scale = mp.mpf(h) ** 2
        P = mp.sqrt(rat(src["response"]) * 10**18) * lam
        a, b = 2 * (D - 1) * lam**2, -2 * (D + 1) * lam**2
        gain = H**4 * factor * P**2 / lam**2 * mp.exp(4 * lam**2)
        source = [mp.exp(a * mp.cos(t) + b * mp.cos(s)) for t, s in phases]
        for i, j in ((1, 0), (0, 1), (1, -1), (-1, 1), (0.5, -0.5), (-0.125, 0.25), (0, 0)):
            X, Y = mp.mpf(i) * B / scale, mp.mpf(j) * C / scale
            x, y = X / P, Y / P
            value = fx = fy = 0
            for (t, s), v in zip(phases, source, strict=True):
                r = t + x - y
                q = s + x + y
                w = mp.exp(a * mp.cos(r) + b * mp.cos(q))
                value += gain * (v - w)
                fx += w * gain / P * (a * mp.sin(r) + b * mp.sin(q))
                fy += w * gain / P * (-a * mp.sin(r) + b * mp.sin(q))
            if abs(i) == 1 or abs(j) == 1:
                check(2 * value > E, str((k, D, h, i, j, mp.nstr(2 * value / E, 10), B, C, H, lam)))
                walls += 1
                continue
            if 2 * value > E:
                continue
            K = E - 2 * value
            check(abs(fx) <= scale * rat(g["force"][0]) and abs(fy) <= scale * rat(g["force"][1]))
            check(
                abs(mp.sin(x) * mp.sin(y) * (mp.cos(x) * mp.cos(y) - 1)) * P**2 <= rat(g["product"])
            )
            for angle in (0, mp.pi / 4, mp.pi / 2, mp.pi * 2 / 3):
                v, w = mp.sqrt(K) * mp.cos(angle), mp.sqrt(K) * mp.sin(angle)
                # N=P²(1−cos(2x)cos(2y))/2, z=P²sin(x)sin(y).
                half = mp.cos(2 * x) * mp.cos(2 * y) * K - 2 * mp.sin(2 * x) * mp.sin(2 * y) * v * w
                half -= (
                    P
                    / 2
                    * (mp.sin(2 * x) * mp.cos(2 * y) * fx + mp.cos(2 * x) * mp.sin(2 * y) * fy)
                )
                clock = -mp.sin(x) * mp.sin(y) * K + 2 * mp.cos(x) * mp.cos(y) * v * w
                clock -= P * (mp.cos(x) * mp.sin(y) * fx + mp.cos(y) * mp.sin(x) * fy)
                check(abs(half) <= M and abs(clock) <= rat(g["clock"]))
                peak = max(peak, abs(half) / M)
                states += 1
    return {"walls": walls, "states": states, "max_curvature_fraction": mp.nstr(peak, 8)}


def endpoints(z):
    """Check all corners of the support windows, and interior charge values."""
    g = z["guard"]
    item = z["plan"]["strongest"][0]
    rec = rows(z["input"]["data"])
    a, b, c = [rec[i] for i in item["rows"]]
    gap = Q(item["gap"])
    times = list(product(*[(x.t - x.width, x.t + x.width) for x in (a, b, c)]))
    weights = [(y - x) / (w - x) for x, y, w in times]
    check([min(weights), max(weights)] == list(map(Q, item["weight"])))
    gap0 = min(b.side * (b.y - a.y * (1 - u) - c.y * u) for u in weights)
    check(gap == gap0)
    best = None
    for j, (q, A, d, h) in product(range(33), coefficients()):
        D = (5 + Q(j, 16)) * z["direction"]
        factor = abs(d * D - h) / Q(g["response"])
        s = abs(q * D - A)
        margin = 2 * (gap - Q(item["exposure"]) - Q(item["cosine"])) - s * Q(g["curvature"]) * Q(
            item["spread"]
        )
        check(margin * factor >= Q(item["minimum"]))
        best = min(best, margin * factor) if best is not None else margin * factor
    check(best == Q(item["minimum"]))


def audit(r):
    for k in (
        "negative",
        "positive",
        "strip",
        "mirror",
        "mean",
        "reverse",
        "wide",
        "light",
        "limited",
        "future",
        "other",
    ):
        endpoints(r[k])
    with mp.workdps(100):
        direct = {k: samples(r[k]) for k in ("strip", "mirror", "wide")}
    check(all(d["walls"] == 120 and d["states"] >= 120 for d in direct.values()))
    cuts = {}
    for k in ("negative", "positive"):
        z = r[k]
        item = z["plan"]["strongest"][0]
        rate = Q(z["charges"][-1]["s"]) * Q(item["spread"])
        cuts[k] = str(2 * Q(item["gap"]) / rate / ENERGY / 100)
    return {"critical_energy_fractions": cuts, "direct": direct}
