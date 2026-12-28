"""Kernel checks of the last arithmetic steps of the clock and gravity tests."""

from dataclasses import replace
from fractions import Fraction as Q

from . import exposure
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat
from .mixing_cover import TAU_LO
from .virial import interpolate, triples

LEMMAS = (
    "VirialLaw.clockHessian",
    "VirialLaw.modeForce",
    "VirialLaw.noExit",
    "VirialLaw.secant",
    "VirialLaw.weight",
    "CasimirLaw.majorant",
) + tuple(
    "ExposureLaw." + v
    for v in (
        "chord",
        "taylor",
        "absorb",
        "share",
        "cross",
        "phaseWork",
        "diagonal",
        "gradient",
        "signal",
        "ellipse",
        "fit",
        "cut",
        "direction",
        "reduced",
        "exposure",
        "byParts",
        "ellipseForce",
        "mixture",
    )
)


def window(p, t, r):
    if "witness" not in r:
        return
    item = r["witness"]
    keys = tuple(item["indices"])
    a, b, c = [t.rows[i] for i in keys]
    lo, hi, _, span = next(s[1:] for s in triples(t.rows) if s[0] == keys)
    if t.uniform:
        lo = hi = (b.t - a.t) / (c.t - a.t)
        span = (b.t - a.t) * (c.t - b.t)

    def fast(k):
        amp = Q(r.get("amplitude", 0))
        if "boundary" not in r or not k.width:
            return amp
        u, v = map(Q, r["boundary"])
        return min(amp, u / k.width + v)

    g = rat(item["gap"])
    cap = rat(item["upper"])
    m = rat(item["margin"])
    facts(p, [f"0 ≤ {rat(lo)}", f"{rat(hi)} ≤ 1", f"{m} ≤ {g}-{cap}"])
    for w in sorted({lo, hi}):
        width = (b.width**2 + interpolate(a.width**2, c.width**2, w)) / 3 if t.uniform else 0
        x, y, z = map(rat, (a.y, b.y, c.y))
        u, v, s = map(rat, (fast(a), fast(b), fast(c)))
        q = rat(w)
        facts(
            p,
            [
                f"{g} ≤ ({b.side})*({y}-((1-{q})*{x}+{q}*{z}))",
                f"{v}+((1-{q})*{u}+{q}*{s})+{rat(r['rate'])}*{rat(span + width)}/2 ≤ {cap}",
            ],
        )
    if r["status"] == "excluded":
        facts(p, [f"0 < {m}"])


def motion(p, t, s, r):
    if "bounds" not in r:
        return
    c = r["bounds"]
    if s["axis"] is None:
        facts(
            p,
            [
                f"0 < {rat(c['threshold'])}",
                f"0 < {rat(c['stiffness'])}",
                f"{rat(c['stiffness'])} ≤ 2*{rat(c['min_eigen'])}/5-{rat(c['neg'])}",
            ],
        )
    else:
        b = rat(r["partition"]["threshold"])
        i, j = map(rat, r["partition"]["cross"])
        k, h, e = map(rat, (t.height, t.signal, t.energy))
        facts(
            p,
            [
                f"0 < {b}",
                f"{b} < {rat(r['partition']['hard'])}",
                f"{b} < {rat(r['partition']['soft'])}",
                f"{b}*{k}*{h}*{i}^5 ≤ {e}",
                f"{e} ≤ {b}*{k}*{h}*{j}^5",
            ],
        )
        low = r["low"]
        d = s["d"]
        if "amplitude" in low:
            a, mu, E = map(rat, (c["a"], low["mu"], low["speed_sq"]))
            l, z = map(rat, low["scale"])
            facts(
                p,
                [
                    f"0 < {mu}",
                    f"{mu} ≤ 1-{rat(low['angle_sq'])}/12",
                    f"{E}*{c['q']} < 4*{k}*{h}*{l}^{d}*{a}",
                    f"{h}*{E}*{z}^{4 - d} ≤ {rat(low['amplitude'])}^2*{mu}*{a}*{k}",
                ],
            )
        if low["status"] == "slope":
            facts(p, [f"{rat(low['scale'][1])} < {rat(low['scale'][0])}"])
        high = r["high"]
        x, y, A, l = (rat(high[q]) for q in ("hard_sq", "soft_sq", "amplitude", "lower"))
        surplus = f"(2*{A}-{x})" if all(s["axis"]) else f"(2*{A})"
        facts(
            p,
            [
                f"{e} ≤ {x}*{k}*{l}^{d - 2}*{rat(c['kx'])}",
                f"{e} ≤ {y}*{k}*{l}^3*{rat(c['ky'])}",
                f"0 ≤ {surplus}",
                f"{x}*{y} ≤ {surplus}^2",
            ],
        )
    for key in ("low", "high"):
        if r[key]["status"] == "scale":
            facts(p, [f"{rat(r[key]['upper_scale'])} < {rat(t.scale.lo)}"])
        window(p, t, r[key])


def conversion(p, n, C, mass, g, item):
    a = rat(C)
    d = n + 2
    v = rat(item["reduced_ev"])
    u = rat(item["conventional_ev"])
    x = rat(mass)
    tau = rat(TAU_LO)
    facts(
        p,
        [
            f"{a}^4*{x}^{4 * n} ≤ {g}^{n}*{v}^{4 * d}*{tau}^{4 * n}",
            f"{a}^4*{x}^{4 * n} ≤ {g}^{n}*{u}^{4 * d}",
        ],
    )


def limits(p, g):
    C = g["constant"]
    for key, item in g["dimensions"].items():
        n = int(key)
        mass = item["upper_ev"]
        conversion(p, n, C, mass, 1, item["minimal"])
        if "initial" in item:
            conversion(p, n, C, item["motion_ev"], 1, item["initial"])
        if "graviton" in item:
            row = item["graviton"]
            k = row["count"]
            conversion(p, n, C, mass, k, row)
            ring = row["if_below_reduced"]
            conversion(p, n, C, ring["upper_ev"], k, ring)
            if "weight_min" in item and ring["stability_ev"] < item["stability_ev"]:
                x = rat(ring["stability_ev"])
                f = rat(item["weight_min"])
                tau = rat(TAU_LO)
                facts(p, [f"{rat(C)}^4 < {x}^8*{f}^{n + 2}*{k}^{n}*{tau}^{4 * n}"])


def certificate(report):
    z = exposure.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 16000")
    spec = z["input"]
    _, t, _, _ = exposure.setup(spec)
    mass = Q(spec["mass_ev"])
    H = rat(spec["matter_ev"])
    facts(p, [f"0 < {rat(t.energy)}", f"0 < {rat(t.height)}", f"0 < {rat(t.scale.hi)}"])
    for item in z["rows"]:
        if "direction" in item:
            q = item["direction"]
            f = rat(q["weight_min"])
            m = rat(item["limit"]["upper_ev"])
            facts(
                p, [f"0 < {f}", f"{f}*{rat(q['cap'])} ≤ {rat(q['penalty'])}", f"{H}^4 < {m}^4*{f}"]
            )
            if item["status"] == "excluded":
                facts(p, [f"{rat(t.weight)} < {f}"])
        elif "spectrum" in item:
            s = item["spectrum"]
            motion(p, t, s, item)
            if "limit" in item:
                limit = item["limit"]
                x = Q(limit["upper_ev"])
                test = replace(
                    t, height=t.height * (x / mass) ** 4, weight=t.weight * (mass / x) ** 4
                )
                motion(p, test, s, limit["proof"])
    limits(p, z["gravity"])
    return (
        "-- Barrier and window comparisons, directional and Planck coefficient bounds.\n"
        "-- The spectral envelopes, dynamics reduction and source measurements are external.\n"
        "import PhysicsCAS.Exposure\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
