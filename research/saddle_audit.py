"""Compare the local spectra to the untranslated exponential and rebuild prior cuts."""

import json
import tomllib
from fractions import Fraction as Q

from mpmath import mp

from physics_cas.mixing_cover import check
from physics_cas.segment_family import family

from .anchor_controls import coefficients
from .budget_inputs import RESPONSE
from .saddle_inputs import OUT, ROOT
from .saddle_source import TRIALS, views
from .segment_source import digest
from .tone_source import HASH, SOURCE
from .vacuum_audit import nodes, rat


def spectral(z):
    p = z["common"]["potential"]
    lam, H, D = (rat(p[k]) for k in ("scale", "height_ev", "D"))
    P2 = rat(p["radius_sq"])
    a, b = 2 * (D - 1) * lam**2, -2 * (D + 1) * lam**2
    ev = mp.mpf("1.602176634e-19")
    c = 299792458
    gamma = (
        4
        * mp.pi
        * mp.mpf("6.67430e-11")
        * 86400**2
        * ev
        / c**2
        * (ev * 2 * mp.pi / (mp.mpf("6.62607015e-34") * c)) ** 3
    )
    factor = gamma * H**4 * mp.exp(4 * lam**2) / lam**2
    pts = nodes(p["scheme"])
    phases = [(mp.mpf(2 * u) / len(pts), mp.mpf(2 * v) / len(pts)) for u, v in pts]
    baseline = mp.fsum(mp.exp(a * mp.cospi(x) + b * mp.cospi(y)) for x, y in phases)
    for trial in z["trials"].values():
        A = []
        K = [[], [], []]
        i, j = trial["shift"]
        for x, y in phases:
            u = x + i - j
            v = y + i + j
            ca, cb, sa, sb = a * mp.cospi(u), b * mp.cospi(v), a * mp.sinpi(u), b * mp.sinpi(v)
            value = mp.exp(ca + cb)
            A.append(value)
            for h, (k, m) in enumerate(((1, 1), (1, -1), (-1, -1))):
                sign = (-1) ** (i + j) if h == 1 else 1
                K[h].append(
                    -sign * factor * value * ((k * sa + sb) * (m * sa + sb) - k * m * ca - cb)
                )
        B = 2 * P2 * factor * (baseline - mp.fsum(A))
        low, hi = map(rat, trial["height"])
        tolerance = mp.mpf("1e-48")
        check(low - tolerance <= B <= hi + tolerance)
        matrix = list(map(mp.fsum, K))
        for v, (x, y) in zip(matrix, trial["matrix"], strict=True):
            check(rat(x) - tolerance <= v <= rat(y) + tolerance)
        a0, b0, c0 = matrix
        mu = (mp.sqrt((a0 - c0) ** 2 + 4 * b0**2) - a0 - c0) / 2
        if mu > 0:
            l, h = map(rat, trial["growth_days"])
            check(l <= 1 / mp.sqrt(mu) <= h)
        else:
            check(trial["growth_days"] is None)
    return len(z["trials"])


def historical(results):
    src = json.loads((OUT / "source.json").read_text())
    check(
        src["archive"] == SOURCE
        and src["sha256"] == HASH
        and src["records"] == 102
        and src["gate"] == 2
    )
    check(set(src["families"]) == set(TRIALS))
    mission = json.loads((ROOT / "reports/anchor/source.json").read_text())["mission"]
    limits = [-mission["lower_at_most"]]
    times = []
    for method in ("adam", "mecm"):
        table = tomllib.loads((ROOT / f"examples/anchor/{method}.toml").read_text())["segments"]
        check(len(table) == mission["segments"] == 19)
        limits.append(min(Q(v[2]) * Q(mission["gain_min"]) for v in table.values()))
        times.extend(Q(t) for v in table.values() for t in v[:2])
    check(min(limits) == 8350)
    out = {k: {} for k in TRIALS}
    for key, label, r in views(results):
        d = results[key]["trials"][label]
        f = family(r)
        v = src["families"][key][label]
        check(len(v["endpoints"]) == 2 and v["input_sha256"] == digest(r))
        check(0 < Q(v["margin"]) == min(Q(u["lower"]) for u in v["endpoints"]))
        check(all(abs(u - f.ref) <= f.horizon for u in times))
        D = Q(r["potential"]["D"])
        check(Q(r["potential"]["response"]) == RESPONSE)
        x, y = f.tube
        caps = []
        for q, a, m, h in coefficients():
            caps.append(
                Q("10.2") * abs(m * D - h) * (1 + abs(q * D - a)) * (x * x + y * y) / RESPONSE
            )
        check(max(caps) < min(limits))
        clocks = {}
        for ch, n in (("E3_E2", 11), ("E3_Cs", 82)):
            g = d["channels"][ch]
            check(g["passed"] and len(g["ends"]) == 2)
            check(
                all(
                    v0["count"] == n and v0["gate"] == "2" and v0["status"] == "possible"
                    for v0 in g["ends"]
                )
            )
            clocks[ch] = str(max(Q(v0["fit"]["required"][1]) for v0 in g["ends"]))
        out[key][label] = {
            "minimum_margin": v["margin"],
            "clock_caps": clocks,
            "gravity_cap": str(max(caps)),
        }
    return out


def audit(results):
    with mp.workdps(120):
        count = sum(spectral(results[k]) for k in (*TRIALS, "first", "small"))
    return {
        "direct": {"digits": 120, "stationary_points": count},
        "historical": historical(results),
    }
