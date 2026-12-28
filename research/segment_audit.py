"""Independent high precision evaluation and historical bounds for study 085."""

import json
import tomllib
from fractions import Fraction as Q
from functools import lru_cache

from mpmath import mp

from physics_cas.mixing_cover import check
from physics_cas.segment_family import family

from .anchor_controls import coefficients
from .budget_inputs import RESPONSE
from .segment_inputs import MODELS, OUT, ROOT
from .segment_source import digest
from .tone_source import HASH, SOURCE
from .vacuum_audit import rat


def history(results):
    src = json.loads((OUT / "source.json").read_text())
    check(
        src["sha256"] == HASH
        and src["archive"] == SOURCE
        and src["records"] == 102
        and src["gate"] == 2
    )
    mission = json.loads((ROOT / "reports/anchor/source.json").read_text())["mission"]
    limits = [-mission["lower_at_most"]]
    times = []
    for k in ("adam", "mecm"):
        rows = tomllib.loads((ROOT / f"examples/anchor/{k}.toml").read_text())["segments"]
        check(len(rows) == mission["segments"] == 19)
        limits.append(min(Q(v[2]) * Q(mission["gain_min"]) for v in rows.values()))
        times.extend(Q(t) for v in rows.values() for t in v[:2])
    q, a, d, h = list(coefficients())[-1]
    check(set(src["families"]) == set(MODELS) and min(limits) == 8350)
    out = {}
    for k in MODELS:
        r = results[k]
        f = family(r)
        v = src["families"][k]
        check(r["status"] == "covered" and v["input_sha256"] == digest(r))
        check(
            0 < Q(v["margin"]) == min(Q(z["lower"]) for z in v["endpoints"])
            and len(v["endpoints"]) == 2
        )
        check(f.horizon == 6500 and all(abs(t - f.ref) <= f.horizon for t in times))
        x, y = f.tube
        D = Q(r["potential"]["D"])
        check(Q(r["potential"]["response"]) == RESPONSE)
        cap = Q("10.2") * abs(d * D - h) * (1 + abs(q * D - a)) * (x * x + y * y) / RESPONSE
        check(cap < 4000)
        guard = r["guard"]
        energy = Q(guard["energy"]["range"][1]) / Q(r["potential"]["budget"][0])
        check(energy < 1)
        clocks = {}
        for ch, n in (("E3_E2", 11), ("E3_Cs", 82)):
            g = r["channels"][ch]["ends"]
            check(
                len(g) == 2
                and all(
                    z["count"] == n and z["status"] == "possible" and z["gate"] == "2" for z in g
                )
            )
            clocks[ch] = str(max(Q(z["fit"]["required"][1]) for z in g))
        out[k] = {
            "source_margin": v["margin"],
            "receivers": clocks,
            "guard_percent": str(energy),
            "mission_upper": str(cap),
            "signal_error": str(f.signal_error),
            "chord_error": str(f.chord_error),
        }
    return out


def evaluate(z, u, time, kind):
    # Direct harmonic fields, with the exact periodic readout applied. No
    # quadratic interpolation, Taylor polynomials or fitted response weights.
    a, b = z["endpoints"]
    s = rat(a["tangent"])

    def coord(pair, period):
        angle = (time - rat(a["reference"])) * 2 * mp.pi / rat(a[period])
        p, q = [(1 - u) * rat(i) + u * rat(j) for i, j in zip(a[pair], b[pair], strict=True)]
        return p * mp.cos(angle) + q * mp.sin(angle)

    x, y = coord("p", "slow"), coord("q", "fast")
    P = mp.sqrt(rat(z["potential"]["radius_sq"]))
    den = P * mp.sqrt(1 + s * s)
    i, j = (x - s * y) / den, (s * x + y) / den
    if kind == "clock":
        return P**2 * mp.sin(i) * mp.sin(j)
    # Swapping the physical axes does not affect this scalar.
    D = rat(z["potential"]["D"])
    q, a, d, h = map(rat, list(coefficients())[-1])
    c = q * D - a
    e = d * D - h
    x = P * mp.sin(i) * mp.cos(j)
    y = P * mp.sin(j) * mp.cos(i)
    return (e * y * (x + c * y) + e * x * (y + c * x)) / rat(RESPONSE)


def test_arcs(results, keys):
    count = 0

    @lru_cache(maxsize=4096)
    def at(name, u, t, kind):
        return evaluate(results[name], rat(u), rat(t), kind)

    with mp.workdps(70):
        for k in keys:
            z = results[k]
            p = z["plan"]
            controls = z["input"]["calendar"]["instruments"]
            for name, side in zip(p["labels"], ("left", "right"), strict=True):
                checks = {Q(i, 4) for i in range(5)}
                checks.update(map(Q, p["contrast"][name]["extrema_at"]))
                for u in checks:
                    for exposure in (
                        [(0, 1)],
                        [(-1, Q(1, 2)), (1, Q(1, 2))],
                        [(-1, Q(1, 3)), (Q(1, 2), Q(2, 3))],
                    ):
                        total = mp.mpf(0)
                        for obs in p["observations"]:
                            t = Q(obs["time"])
                            channel = controls[obs["instrument"]]
                            r = Q(channel["radius"])
                            y = mp.fsum(
                                rat(b) * at(name, u, t + a * r, channel["kind"])
                                for a, b in exposure
                            )
                            A, B, C = [tuple(map(rat, pair)) for pair in obs[side]]
                            for j, direction in ((0, 1), (1, -1)):
                                edge = (
                                    (1 - rat(u)) * A[j]
                                    + rat(u) * B[j]
                                    - rat(u * (1 - u)) * C[1 - j]
                                )
                                check(direction * (y - edge) >= 0)
                            total += rat(obs["weight"]) * y
                            count += 1
                        lo, hi = map(rat, p["contrast"][name]["interval"])
                        check(lo <= total <= hi)
    return {"precision": 70, "cases": count}
