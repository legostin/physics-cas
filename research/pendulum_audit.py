"""Independent heat integrals, gravity conversion, additional clocks and force checks."""

import json
import tomllib
from fractions import Fraction as Q
from math import ceil

from physics_cas.casimir_shells import check

from .anchor_controls import coefficients
from .budget_inputs import GRAVITY, RESPONSE, ROOT
from .casimir_heat import CTX as ctx
from .casimir_heat import hessian
from .exposure_audit import convert
from .pendulum_inputs import MATCH, NAMES, OUT, SPLIT
from .pendulum_source import HASH, SOURCE, digest


def heat(blocks, m):
    """Richardson projection of the quartic curvature from an unexpanded heat integral."""
    f = ctx.mpf

    def projected(lam, order):
        gx, gy, a, b, c = hessian(blocks, lam**2, size=order)
        check(max(abs(gx), abs(gy)) < f("1e-46"))
        return (a + 2 * b + c) / (m * m * lam**4)

    x = f("1e-8")
    v = projected(x, 72)
    check(abs(v - projected(x, 48)) < abs(v) * f("1e-11"))
    c = 2 * projected(x / 2, 72) - v
    check(abs(c - v) < abs(c) * f("1e-6") and c > 0)
    return c


def frequency(r, c):
    f = ctx.mpf
    t = r["input"]
    m = r["calibration"]["matched"]
    check(m["axis"] == 0)
    h = 299792458 * f("6.62607015e-34") / (2 * ctx.pi)
    e = f("1.602176634e-19")
    gamma = 4 * ctx.pi * f(str(GRAVITY)) * 86400**2 * e / 299792458**2 * (e / h) ** 3
    n = r["dimension"]
    count = (n + 4) * (n + 1) // 2
    check(count == r["calibration"]["multiplicity"])
    omega = 2 * ctx.pi / f(t["period"])
    norm = ctx.fsum(f(x) ** 2 for x in t["initial"]["fast"])
    shift = m["frequency"] ** 2 * norm / (8 * f(str(RESPONSE)) * 10**18)
    check(abs(shift - f(m["shift"])) < f("1e-70"))
    lo, hi = map(f, m["scale"])
    roots = []
    for x in (*t["momentum_ev"], "510998.95069"):
        K = gamma * count * f(x) ** 4

        # The quartic wave comes entirely from four weight-one insertions.
        def residual(lam, K=K):
            a = c * (1 - 10 * lam**2 / 8) ** 2 * ctx.exp(-10 * lam**2)
            return K * m["frequency"] ** 2 * a * (lam**2 - shift) - omega**2

        check(residual(lo) < 0 < residual(hi))
        q = ctx.findroot(residual, (lo, hi))
        check(lo < q < hi and abs(residual(q)) < f("1e-80"))
        roots.append(q)
    return {
        "coefficient": ctx.nstr(c, 13),
        "nominal_root": ctx.nstr(roots[-1], 13),
        "matched": m["scale"],
        "period": t["period"],
    }


def scales(r):
    n = r["dimension"]
    # Use the two corners directly. M and lambda both increase both masses.
    l, h = r["calibration"]["matched"]["scale"]
    a, b = [
        convert(n, v, 1, {"gravity": str(GRAVITY), "scale": [0, s]})
        for v, s in zip(r["input"]["momentum_ev"], (l, h), strict=True)
    ]
    return {
        "reduced_mev": [ctx.nstr(a[0] / 10**6, 10), ctx.nstr(b[0] / 10**6, 10)],
        "conventional_mev": [ctx.nstr(a[1] / 10**6, 10), ctx.nstr(b[1] / 10**6, 10)],
        "numerical": True,
    }


def gravity(results):
    meta = json.loads((ROOT / "reports/anchor/source.json").read_text())["mission"]
    limits = {"negative": -meta["lower_at_most"]}
    span = []
    for key in ("adam", "mecm"):
        table = tomllib.loads((ROOT / f"examples/anchor/{key}.toml").read_text())["segments"]
        check(len(table) == meta["segments"] == 19)
        limits[key] = min(Q(v[2]) * Q(meta["gain_min"]) for v in table.values())
        span.extend(Q(t) for v in table.values() for t in v[:2])
    # Each charge is separately affine in D and the common nuclear correction.
    # Bound the two factors independently, then take their product.
    qs = list(coefficients())
    edge = [(a * D - b, d * D - h) for a, b, d, h in (qs[0], qs[-1]) for D in (-7, -5)]
    s = max(abs(a) for a, _ in edge)
    delta = max(abs(b) for _, b in edge)
    bounds = {}
    for k in SPLIT:
        r = results[k]
        o = r["orbit"]
        x, y, P = map(Q, (o["tube"], o["tube_slow"], r["calibration"]["matched"]["radius"][1]))
        T = Q(r["input"]["horizon"])
        day = Q(r["input"]["initial"]["reference"])
        check(day - T <= min(span) <= max(span) <= day + T)
        cap = 10 * Q("1.02") * delta * (1 + s) * min(x * x + y * y, P * P) / RESPONSE
        check(cap < min(limits.values()))
        bounds[k] = ceil(cap)
    return {
        "segments": 19,
        "source_max": str(s),
        "contrast_max": str(delta),
        "limits": {k: str(v) for k, v in limits.items()},
        "filtered_upper": bounds,
    }


def transfer(r):
    effects = {}
    for k, item in r["channels"].items():
        check(item["status"] == "possible")
        endpoints = item["endpoints"]
        base = Q(endpoints[0]["constant"]["required"][0])
        outer = [t["fit"]["gates"][str(base)]["outer"] for t in endpoints]
        check(all(t["active"] == outer[0]["active"] and Q(t["gap"]) > 0 for t in outer))
        check(all(t["count"] == {"E3_Cs": 82, "E3_E2": 11}[k] for t in endpoints))
        # The SAME two inequalities conflict at the constant's score.
        # Their gap is affine on the positive response interval.
        effects[k] = {
            "constant": str(base),
            "active": outer[0]["active"],
            "min_gap": str(min(Q(t["gap"]) for t in outer)),
            "worst_upper": str(max(Q(t["fit"]["required"][1]) for t in endpoints)),
        }
    return effects


def source_check(results):
    data = json.loads((OUT / "source.json").read_text())
    check(
        data["sha256"] == HASH
        and data["archive"] == SOURCE
        and data["gate"] == 2
        and data["records"] == 102
    )
    check(data["trials"].keys() == SPLIT.keys())
    for k, t in data["trials"].items():
        r = results[k]
        a, b = t["early"], t["late"]
        check(t["input_sha256"] == digest(r) and t["training"] == int(SPLIT[k][0]))
        check(a["count"] == 94 and b["count"] == 8)
        if k in MATCH:
            check(a["inside"] == 94 and b["inside"] == 8)
            check(min(Q(u["margin"][0]) for u in (a, b)) > Q("0.4378"))
        elif k == "allsingle":
            check(a["violated"] == a["separated"] == 3 and b["violated"] == 2)
        else:
            check(a["inside"] == 94 and b["separated"] == 8)
            check(Q(b["min_phase_excess"]) > Q("26.56"))
    return data["trials"]


def audit(results):
    checks = {}
    for k in NAMES:
        r = results["all" + k]
        blocks = next(
            v["blocks"] for v in results["plusscan0"]["rows"] if v["id"] == r["input"]["pick"]
        )
        c = heat(blocks, r["calibration"]["matched"]["frequency"])
        for key in ("early" + k, "all" + k):
            checks[key] = frequency(results[key], c) | scales(results[key])
    return {
        "heat": checks,
        "quadrature": [48, 72],
        "digits": ctx.dps,
        "gravity": gravity(results),
        "receivers": {k: transfer(results[k]) for k in MATCH},
        "source": source_check(results),
    }
