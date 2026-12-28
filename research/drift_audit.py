"""Independent audits of physical envelopes and the signed frequency cuts."""

import json
from fractions import Fraction as Q

from mpmath import mp

from physics_cas.casimir_shells import check

from .drift_inputs import LABELS, OUT, WINDOWS
from .drift_source import HASH, digest

ctx = mp.clone()
ctx.dps = 65


def span(phase):
    """Exact integral of |sin| between zero and a nonnegative angle."""
    n = int(phase / ctx.pi)
    return 2 * n + 1 - ctx.cos(phase - n * ctx.pi)


def profile(z):
    """Compare with the trigonometric force, restoring no Taylor terms."""
    f = ctx.mpf
    S = f(z["signal"])
    count = 0
    for c in z["cases"]:
        slow, fast = c["slow"], c["fast"]
        K = f(c["strength"][0])
        e = f(c["energy"])
        m = c["frequency"]
        for a in map(f, c["original"]):
            w = m * ctx.sqrt(a * K)
            for typ in ("slow", "fast", "short"):
                case = slow if typ == "slow" else fast
                if typ == "slow":
                    l = (e / (f(slow["q"]) * K * S * a)) ** f("0.25")
                    h = ctx.mpf(2) * ctx.pi / (38 * w)
                else:
                    l = 2 * ctx.pi / ((38 if typ == "fast" else f("20.4")) * w)
                    h = 2 * ctx.pi / (f("20.4") * w) if typ == "fast" else f(c["cap"])
                check(l < h)
                for i in range(9):
                    lam = l * (h / l) ** (f(i) / 8)
                    D = K * S * a * lam**4
                    q = e / D
                    alpha = ctx.acos(1 - q / 2)
                    u2 = q / f(case["efficiency"])
                    beta = 1 - u2 / 8 if typ == "slow" else f(1)
                    check(alpha**2 <= u2 and beta > 0)
                    nu = w * lam * ctx.sqrt(beta)
                    if typ == "slow":
                        check(2 * ctx.pi / nu < slow["period"])
                    for j in range(19):
                        p = alpha * j / 18
                        term = beta * m * ctx.sin(p / m) - ctx.cos(p / m) * ctx.sin(p)
                        force = m * D * abs(term) + e
                        if typ == "short":
                            allowance = f(fast["ratio"]) - f(fast["peak"]) / (
                                K * m * m * f(c["original"][0]) * f(c["cap"]) ** 2
                            )
                            check(force / nu**2 <= allowance)
                        else:
                            check(force + f(case["drive"]) <= f(case["residual"]))
                        count += 1
    return count


def points(report):
    r = report["input"]
    n = len(r["windows"])
    shift = Q(r["spread"]) / 2
    anchors = list(map(Q, r["anchors"]))
    fresh = []
    for idx, t, y, sign, arc, d in report["points"]:
        check(0 <= idx < n)
        mid, h, v, s, _ = r["windows"][idx]
        check(s == sign and Q(y) == Q(v) - s * shift and abs(Q(t) - Q(mid)) <= Q(h))
        check(0 <= arc < len(anchors) and Q(d) + anchors[arc] == Q(t))
        fresh.append((idx, Q(t), Q(y), s, arc, Q(d)))
    return fresh


def check_cut(table, band, z):
    """Rebuild a bound with complex exponentials and Euclidean norms.

    Also compute actual absolute sine integrals at the right endpoint.
    Neither the optimizer nor the original trig approximation is reused.
    """
    f = ctx.mpf
    lo, hi = map(Q, band["period"])
    A, R = map(f, [band["amplitude"], band["residual"]])
    tick = 1 / hi
    check(list(map(Q, z["frequency"])) == [tick, 1 / lo])
    used = set()
    best = []
    for stop, weights, g in z["cells"]:
        h = Q(stop)
        check(tick <= h <= 1 / lo and weights and Q(g) > 0)
        total = sum(u for _, u in weights)
        level = time = origin = 0
        for i, u in weights:
            check(u > 0)
            j, t, y, s, a, dt = table[i]
            used.add(LABELS[j])
            level += s * u
            time += s * u * t
            origin += s * u * (y - Q(z["slope"]) * t)
        check(level == 0 and z["side"] * time >= 0)
        values = []
        for freq, full in ((tick, True), (h, False)):
            w = 2 * ctx.pi * f(str(freq))
            jump = 2 * ctx.pi * f(str(h - tick)) if full else f(0)
            loss = f(0)
            arcs = {}
            for i, u in weights:
                _, _, _, s, a, d = table[i]
                dt = f(str(d))
                x = abs(dt) * w
                area = min(x * x / 2, x, (99 * x + 25) / 140) if full else span(x)
                loss += u * (R * area / w**2 + A * abs(dt) * jump)
                arcs[a] = arcs.get(a, 0) + s * u * ctx.exp(ctx.j * w * dt)
            value = (f(str(origin)) - loss - A * ctx.fsum(abs(v) for v in arcs.values())) / total
            check(value >= f(g))
            values.append(value)
        best.append(values)
        tick = h
    check(tick == Q(z["until"]) == 1 / lo)
    return {
        "cells": len(best),
        "active": sorted(used),
        "complex_min": ctx.nstr(min(a for a, _ in best), 10),
        "right_min": ctx.nstr(min(b for _, b in best), 10),
        "margin": str(min(Q(w[-1]) for w in z["cells"])),
    }


def audit(results):
    data = json.loads((OUT / "source.json").read_text())
    check(data["sha256"] == HASH and data["contrast_sha256"] == digest(WINDOWS))
    check(
        data["records"] == 102
        and data["conditions"] == 23
        and data["windows"] == 19
        and data["gate"] == 2
    )
    info = {}
    for k in ("allFive", "calibrated"):
        report = results[k]
        table = points(report)
        info[k] = [
            check_cut(table, test["band"], c)
            for test in report["tests"]
            for c in test["cuts"]
            if "amplitude_test" not in c
        ]
    num = profile(results["allFive"]["reduction"])
    return {"clock": data, "digits": ctx.dps, "checks": info, "force_points": num}
