"""Reduce a torus model to a driven optical oscillator for all allowed states."""

from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil

from . import exposure
from .casimir_shells import PI, check, lower, upper
from .evolve_model import coupling, root
from .exposure_regimes import correction, high, partition
from .exposure_spectrum import compile_spectrum, estimates
from .mixing_cover import TAU_HI, TAU_LO, Row
from .radiative import interval
from .virial import triples


@lru_cache(maxsize=32)
def curvature(rows):
    # A robust window implies a bound even at either end. Work with the
    # disjoint point tests in the original common calibration.
    pts = tuple(
        Row(v, Q(0), r.y, r.side, r.group) for r in rows for v in (r.t - r.width, r.t + r.width)
    )
    return max(((2 * g / u, idx) for idx, _, _, g, u in triples(pts)), default=(Q(0), ()))


def separate(rows, T, A, slopes):
    """Each window may constrain a single point or two antipodal times.

    Midpoints of pairs must stay T/4 away from both ends. The mean signal
    within each chosen pair has absolute value at most A.
    """

    def centers(r):
        w = r.width - T / 4
        return () if w < 0 else (r.t - w, r.t + w)

    out = []
    for sign, b in zip((1, -1), slopes, strict=True):
        best = None
        for i, u in enumerate(rows):
            if u.side != 1:
                continue
            for j, v in enumerate(rows):
                if v.side != -1:
                    continue
                for a in centers(u):
                    for d in centers(v):
                        if sign * (a - d) <= 0:
                            continue
                        margin = u.y - v.y - b * (a - d) - 2 * A
                        if best is None or margin > best[0]:
                            best = margin, i, j, a, d
        if best is None:
            return None
        gap, i, j, a, d = best
        out.append({"pair": [i, j], "centers": [str(a), str(d)], "margin": str(lower(gap))})
    return {
        "period": str(T),
        "amplitude": str(A),
        "bounds": out,
        "status": "excluded" if all(Q(p["margin"]) > 0 for p in out) else "open",
    }


def angle(q):
    """If 2(1-cos p)<=q<4 in the well of zero then p^2<=alpha."""
    check(0 < q < 4)
    a = upper(PI.hi**2 * q / 4)
    for _ in range(4):
        a = min(a, upper(q / (1 - a / 12)))
    return a


def describe(s, t, c, K, radii, curve):
    """Bound all angles in the low-barrier branch of 092.

    The dominant coefficient is exact but not known in closed form.
    Only its interval enters. The positive fifth-order modes are left
    intact so no rescaling of the true leading force is required.
    """
    cap, short, split = radii
    m = sum(map(abs, s["axis"]))
    a = interval(s["modes"][0]["value"])
    coeff = K * a.scale(m * m)
    S = t.signal
    N = K.hi * S
    e = upper(t.energy + 4 * N * c["loss"] * cap**6)
    forces = c["fx"] + c["fy"]
    info = {
        "frequency": m,
        "original": a.record(),
        "strength": K.record(),
        "cap": str(cap),
        "height": str(N),
        "energy": str(e),
        "tail": str(c["loss"]),
        "nonleading": str(forces),
        "order": t.order,
        "background": list(map(str, t.background)),
        "weight": str(t.weight),
    }

    def limit(T):
        return min(cap, upper(TAU_HI / (T * root(coeff.lo).lo)))

    def drive(y):
        # P times a global bound on the acceleration other than the main term.
        # The second term uses both absolute first moments and positivity:
        # |grad V_m|^2 <= 2 V_m sup |Hess V_m|.
        matter = min(
            2 * N * y**5 * correction(t, 1, y), root(e * N * y**5 * correction(t, 2, y)).hi
        )
        return upper(N * y**5 * forces + matter)

    def size(q):
        alpha = angle(q)
        mu = lower(1 - alpha / 12)
        if mu <= 0:
            return None
        # For the true D=K S a4 λ^4 use u²=e/(D·mu) and
        # m·D·u³ <= m·e·sqrt(q/mu^3). The tube radius u is fixed on a trajectory.
        cubic = upper(m * e * root(q / mu**3).hi)
        return max(alpha, upper(q / mu)), mu, cubic

    l = lower(TAU_LO / (split * root(coeff.hi).hi))
    if l <= 0:
        return info | {"status": "open", "by": "frequency"}
    qs = upper(e / (K.lo * S * a.lo * l**4))
    if qs >= 4:
        return info | {"status": "open", "by": "fast barrier"}
    tube = size(qs)
    if not tube:
        return info | {"status": "open", "by": "fast angle"}
    alpha, mu, cubic = tube
    base = upper(e + cubic * (Q(1, 6) + Q(2, 3 * m * m)))
    fast_cap = limit(short)
    amp = root(S * e / (coeff.lo * mu)).hi
    # For period <= short use Duhamel only for a half turn.
    # drive(λ)/ω0² is bounded by its envelope at the top of the branch.
    rho = upper(base * (short / TAU_LO) ** 2 + drive(cap) / (coeff.lo * cap**2))
    fast = {
        "minimum": str(l),
        "q": str(qs),
        "angle": str(alpha),
        "efficiency": str(mu),
        "cubic": str(cubic),
        "direct": str(base),
        "upper": str(fast_cap),
        "drive": str(drive(fast_cap)),
        "peak": str(drive(cap)),
        "ratio": str(rho),
        "amplitude": str(amp),
        "residual": str(upper(base + drive(fast_cap))),
    }
    info["fast"] = fast
    # Longer period. Curvature bounds D below before any assumption on
    # whether the hard coordinate can cross a full half-turn.
    slow_cap = limit(split)
    G = drive(slow_cap)
    gap = curve - e - G
    if gap <= 0:
        return info | {"status": "open", "by": "curvature"}
    coarse = upper(e * m / gap)
    if coarse >= 2:
        return info | {"status": "open", "by": "barrier"}
    q = upper(1 / ((gap / (e * m)) ** 2 + Q(1, 4)))
    tube = size(q)
    if not tube:
        return info | {"status": "open", "by": "slow angle"}
    alpha, mu, cubic = tube
    beta = lower(1 - alpha / 8)
    if beta <= 0:
        return info | {"status": "open", "by": "balance"}
    rate = upper(e + G + cubic * (Q(1, 24) + alpha / 120 + Q(2, 3 * m * m)))
    # ν²=β ω0² with β fixed from the upper phase bound for this
    # trajectory. Use the worst allowed β for the amplitude and period.
    norm = root(S * e / (coeff.lo * min(beta, mu))).hi
    w4 = lower(m**4 * K.lo * a.lo * e * beta**2 / (S * q))
    if w4 <= 0:
        return info | {"status": "open", "by": "period"}
    end = ceil(TAU_HI / root(root(w4).lo).lo)
    slow = {
        "upper": str(slow_cap),
        "drive": str(G),
        "gap": str(lower(gap)),
        "coarse": str(coarse),
        "q": str(q),
        "angle": str(alpha),
        "efficiency": str(mu),
        "balance": str(beta),
        "cubic": str(cubic),
        "frequency_fourth": str(w4),
        "period": max(end, ceil(split)),
        "amplitude": str(norm),
        "residual": str(rate),
    }
    return info | {"slow": slow, "status": "bounded"}


def regions(spec, short, split, C):
    """Common barrier estimates for a supplied lower bound on curvature."""
    src = spec["source"]
    samples, t, _, _ = exposure.setup(src)
    ids = spec["picks"]
    check(
        isinstance(ids, list)
        and 1 <= len(ids) <= 64
        and all(isinstance(z, list) and all(type(i) is int for i in z) for z in ids)
    )
    which = {tuple(r["id"]): r for r in samples if r["id"] in ids}
    check(len(ids) == len(which) == len(set(map(tuple, ids))))
    mass = interval(spec["momentum_ev"])
    check(0 < mass.lo <= mass.hi <= 10**20)
    sign = src["source"]["sign"]
    G, H, M = map(Q, (src["gravity"], src["matter_ev"], src["mass_ev"]))
    for code in ids:
        model = which[tuple(code)]
        n = model["dimension"]
        g = spec["multiplicity"]
        if g == "graviton":
            g = (n + 4) * (n + 1) // 2
        check(type(g) is int and 1 <= g * sign <= 10**9 and abs(g) * mass.lo**4 >= M**4)
        K = coupling(G) * mass.power(4).scale(abs(g))
        test = replace(t, height=K.lo, weight=(H / mass.lo) ** 4 / abs(g), uniform=False)
        s = compile_spectrum(model, t.scale.power(2), sign, src["cut"], src["stop"])
        item = {"id": code, "dimension": n, "count": g}
        if (
            s["status"] != "bounded"
            or s["d"] != 4
            or not s["axis"]
            or all(s["axis"])
            or s["absorbed"]
        ):
            item.update(status="open", by="spectrum")
            yield item, test, s
            continue
        c = estimates(s, t.scale.hi, Q(1, 8), Q(5, 2), Q(1, 4)) or estimates(
            s, t.scale.hi, Q(1, 10), Q(9, 5), Q(1, 8)
        )
        p = partition(c, test, 4) if c else None
        if not p:
            item.update(status="open", by="split")
            yield item, test, s
            continue
        high_box = high(c, test, 4, False, p)
        cap = min(t.scale.hi, Q(p["cross"][1]))
        info = describe(s, test, c, K, (cap, short, split), C)
        item.update(
            info,
            partition=p,
            high_amplitude=high_box["amplitude"],
            well=[str(c["kx"]), str(c["ky"])],
        )
        yield item, test, s


def physical(spec, rows, loose, slopes, short, split):
    C, indices = curvature(rows)
    records = list(regions(spec, short, split, C))
    t = records[0][1]
    out = {
        "curvature": str(C),
        "endpoints": list(indices),
        "signal": str(t.signal),
        "budget": str(t.energy),
        "cases": [v[0] for v in records],
    }
    if any(item["status"] == "open" for item in out["cases"]):
        return out | {"status": "open", "by": "dynamics"}
    high_limit = max(Q(r["high_amplitude"]) for r in out["cases"])
    short_limit = upper(PI.hi / 2 * max(Q(r["fast"]["ratio"]) for r in out["cases"]))
    out["high"] = separate(loose, Q(0), high_limit, slopes)
    out["short"] = separate(loose, short, short_limit, slopes)
    if any(not out[k] or out[k]["status"] != "excluded" for k in ("high", "short")):
        return out | {"status": "open", "by": "contrast"}
    bands = []
    for key, l, h in (
        ("fast", short, split),
        ("slow", split, max(r["slow"]["period"] for r in out["cases"])),
    ):
        m = max(Q(r[key]["amplitude"]) for r in out["cases"])
        R = max(Q(r[key]["residual"]) for r in out["cases"])
        bands.append(
            {"period": [str(l), str(h)], "amplitude": ceil(m), "residual": str(upper(R, 10000))}
        )
    return out | {"status": "bounded", "bands": bands}
