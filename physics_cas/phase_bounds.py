"""A phase coherent bound even when the softer field changes appreciably."""

from dataclasses import replace
from fractions import Fraction as Q
from math import ceil, factorial

from . import drift, vacuum
from .casimir_bounds import exp_interval
from .casimir_shells import check, lower, upper
from .drift_bounds import regions
from .evolve_model import root
from .exposure_spectrum import estimates
from .mixing_cover import TAU_HI, TAU_LO
from .phase_cover import Band
from .shield_fourier import Group
from .vacuum_series import Box, walks
from .virial import triples


def pair(rows, A, spread, b):
    """A lower bound after an upper one forces a positive time moment."""
    top = None
    for i, r in enumerate(rows):
        if r.side != 1:
            continue
        for j, t in enumerate(rows):
            if t.side != -1:
                continue
            near = r.t - t.t - r.width - t.width
            if near <= 0:
                continue
            far = r.t - t.t + r.width + t.width
            jump = spread if r.group != t.group else Q(0)
            dt = near if b < 0 else far
            gap = r.y - t.y - jump - 2 * A - dt * b
            if top is None or gap > top[0]:
                top = gap, i, j, dt, jump
    if top is None or lower(top[0]) <= 0:
        return None
    gap, i, j, d, jump = top
    return {
        "indices": [i, j],
        "margin": str(lower(gap)),
        "duration": str(d),
        "slope": str(b),
        "jump": str(jump),
        "amplitude": str(A),
    }


def contrast(rows, spread):
    merged = tuple(replace(r, group="common") for r in rows)
    best = (Q(0), ())
    curve = (Q(0), ())
    for ids, _, _, g, d in triples(merged):
        if len({rows[i].group for i in ids}) > 1:
            g -= spread
        if g > best[0]:
            best = g, ids
        if 2 * g / d > curve[0]:
            curve = 2 * g / d, ids
    return best, curve


def balance(q):
    # When q*=e/D<=1 the chord and two Taylor steps give
    # phi^2 <= 6*q*/5, hence phi^2 <= q*/(1-q*/10).
    check(0 < q <= 1)
    mu = lower(1 - q / 10)
    u = upper(q / mu)
    beta = lower(1 - u / 8)
    return mu, u, beta


def data(r, S):
    K = Q(r["strength"][0])
    a = Q(r["original"][0])
    e = Q(r["energy"])
    m = r["frequency"]
    q = max(Q(r[k]["q"]) for k in ("slow", "fast"))
    if q > 1:
        return None
    mu, u, beta = balance(q)
    w = lower(m**4 * K * a * e * beta**2 / (S * q))
    scale = Q(r["strength"][1]) * Q(r["original"][1]) * m**2
    if w <= 0:
        return None
    first = lower(TAU_LO / (root(scale).hi * Q(r["cap"])), 10**6)
    last = upper(TAU_HI / root(root(w).lo).lo, 10**6)
    amp = root(S * e / (K * a * m * m * beta)).hi
    return {
        "q": str(q),
        "mu": str(mu),
        "square": str(u),
        "balance": str(beta),
        "fourth": str(w),
        "period": [str(first), str(last)],
        "amplitude": str(amp),
    }


def harmonics(src):
    torus = src["source"]["source"]
    group = Group.parse(torus["scheme"])
    v = vacuum.study(torus["source"])
    cap = max(abs(Q(k)) for k in v["coupling"])
    k = vacuum.first(group)
    return group, k, cap


def hard(t, s, r, tail):
    group, k, cap = tail
    if s["axis"][1] != 0 or any(w[2] for _, _, w in walks(group, k)):
        return None
    # At the lowest matter order the only nonconstant waves depend on X.
    # Evaluate the x-force using |sin jx| <= |jx|. All higher orders
    # are bounded by the unprojected walk majorant at the barrier scale.
    d = Q(r["cap"])
    n = estimates(s, d, Q(1, 8), Q(5, 2), Q(1, 4)) or estimates(s, d, Q(1, 10), Q(9, 5), Q(1, 8))
    if not n:
        return None
    z = 4 * cap
    ratio = (k + 1) * z * d**2 / k**2
    check(0 < ratio < 1 and t.order == 2 * k and k >= 4)
    mass = group.order * exp_interval(Box(Q(0), 4 * d**2)).hi * z**k / factorial(k)
    rest = upper(mass * root(Q(2)).hi * k * ratio / (1 - ratio))
    return {
        "fx": str(n["fx"]),
        "leading": str(t.background[1]),
        "remainder": str(rest),
        "order": 2 * k,
        "walks": [list(w) for _, _, w in walks(group, k)],
    }


def profile(r, S, lo, hi):
    e = Q(r["energy"])
    a = Q(r["original"][0])
    K = Q(r["strength"][0])
    N = Q(r["height"])
    W = Q(r["weight"])
    m = r["frequency"]
    base = K * a * m * m
    # The comparison period is never shorter than the linear one.
    scaleH = Q(r["strength"][1]) * Q(r["original"][1]) * m * m
    l = lower(TAU_LO / (hi * root(scaleH).hi))
    q = Q(r["global"]["q"])
    if l > 0:
        q = min(q, upper(e / (K * S * a * l**4)))
    mu, u, beta = balance(q)
    y = min(Q(r["cap"]), upper(TAU_HI / (lo * root(base * beta).lo)))
    info = r["hard"]
    k = info["order"]
    fx = upper(N * Q(info["fx"]) * y**5)
    lead = upper(N * W * y ** (k - 2) * Q(info["leading"]) * root(e / (K * S * a * mu)).hi / m)
    residual = upper(N * W * y**k * Q(info["remainder"]))
    cubic = upper(m * e * root(q / mu**3).hi * (Q(1, 24) + u / 120))
    A = root(S * e / (base * beta)).hi
    delta = upper(A * u / (6 * m * m))
    rate = upper(e / 2 + fx + lead + residual + cubic)
    return {
        "minimum": str(l),
        "maximum": str(y),
        "q": str(q),
        "mu": str(mu),
        "square": str(u),
        "balance": str(beta),
        "casimir": str(fx),
        "matter": str(lead),
        "rest": str(residual),
        "cubic": str(cubic),
        "amplitude": str(A),
        "drive": str(rate),
        "error": str(delta),
    }


def physical(prior, rows, slopes, spread, segments):
    drift.setup(prior)
    check("source" in prior)
    (g, ids), (C, keys) = contrast(rows, spread)
    src = prior["source"]
    tail = harmonics(src)
    cases = []
    active = []
    bands = []
    short, split = map(Q, prior["split"])
    check(0 < short < split)
    out = {
        "contrast": str(g),
        "indices": list(ids),
        "curvature": str(C),
        "triple": list(keys),
        "cases": cases,
        "envelopes": bands,
    }
    first = segments[0][0]
    last = segments[-1][1]
    for idx, (r, t, s) in enumerate(regions(prior, short, split, C)):
        cases.append(r)
        S = t.signal
        out.update(signal=str(S), budget=str(t.energy))
        if r["status"] != "bounded":
            return out | {"status": "open", "by": "dynamics"}
        a = data(r, S)
        if not a:
            return out | {"status": "open", "by": "angle"}
        r["global"] = a
        B = max(Q(a["amplitude"]), Q(r["high_amplitude"]))
        if 2 * B < g:
            r.update(method="contrast", margin=str(g - 2 * B))
            continue
        proof = pair(rows, B, spread, slopes[1])
        if proof:
            r.update(method="pair", constraint=proof)
            continue
        closed = pair(rows, Q(r["high_amplitude"]), spread, slopes[1])
        far = pair(rows, Q(a["amplitude"]), spread, slopes[0])
        if not (closed and far):
            return out | {"status": "open", "by": "baseline"}
        r.update(method="phase", high=closed, far=far)
        l, h = map(Q, a["period"])
        if not first <= l <= h <= last:
            return out | {"status": "open", "by": "range"}
        force = hard(t, s, r, tail)
        if not force:
            return out | {"status": "open", "by": "harmonics"}
        r["hard"] = force
        active.append((idx, l, h))

    for l, h, p in segments:
        entries = []
        for idx, u, v in active:
            if l <= v and u <= h:
                entries.append({"index": idx} | profile(cases[idx], S, l, h))
        if not entries:
            continue

        def worst(key, entries=entries):
            return max(Q(v[key]) for v in entries)

        band = Band(
            (l, h),
            Q(ceil(worst("amplitude"))),
            upper(worst("drive"), 10**5),
            upper(worst("error"), 10**5),
            p,
        )
        bands.append({"band": band.record(), "entries": entries})
    return out | {"status": "bounded"}
