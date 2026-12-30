"""Cross-check the orbit test and the energy with finite phases and theta quadrature."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

from physics_cas.casimir_shells import check
from physics_cas.radiative_orbits import candidates
from physics_cas.shield_fourier import Group

from .hessian_audit import (
    ctx,
    gamma,
    grid,
    logtheta,
    mid,
    phases,
    profiles,
    val,
    within,
)
from .twins_inputs import cases


def vectors(blocks):
    """Direct differentiation, grouping Taylor data only after trigonometric evaluation."""
    rows = [v for block in profiles([b.record() for b in blocks[1:]]) for v in block]
    result = []
    for k in range(1, len(rows) + 1):
        data = [sum(v[0] ** k for v in rows)]
        for h, (i, j) in enumerate(((1, 1), (1, 2), (2, 2))):
            data.append(
                sum(
                    k
                    * (
                        v[0] ** (k - 1) * v[3 + h]
                        + ((k - 1) * v[0] ** (k - 2) * v[i] * v[j] if k > 1 else 0)
                    )
                    for v in rows
                )
            )
        result.append(tuple(int(ctx.nint(t * 10**60)) for t in data))
    return result


def inspect(report):
    g = Group.parse(report["scheme"])
    data = report["catalogue"]
    models = report["input"]
    rows = list(candidates(g, models["extra"], models["winding"], None))
    check([d["id"] for d, b in rows] == [v["id"] for v in data["samples"]])
    x = [vectors(b) for d, b in rows]
    misses = Counter()
    found = []
    for i, j in combinations(range(len(x)), 2):
        a, b = x[i], x[j]
        if len(a) != len(b):
            misses["0"] += 1
        elif a == b:
            found.append([i, j])
        else:
            misses[
                str(next(k for k, (u, v) in enumerate(zip(a, b, strict=True), 1) if u != v))
            ] += 1
    check(sorted(found) == sorted(sorted(t["pair"]) for t in data["twins"]))
    check(dict(misses) == data["mismatch"])
    return len(rows) * (len(rows) - 1) // 2


def shifted(blocks, l, x, y):
    """Construct the original log radii with independent first derivatives."""
    u, v = x - y, x + y
    rows = []
    for b in blocks:
        amp = l**b.weight * ctx.sqrt(val(b.a) - val(b.b) * l * l)
        h, k = b.shift
        for i, j in phases(b.group.record()):
            r = dx = dy = ctx.zero
            for p, q, s, t, a in b.terms:
                angle = p * u + q * v + 2 * ctx.pi * val((i + h) * s + (j + k) * t)
                mag = amp * val(a)
                r += mag * ctx.cos(angle)
                dx -= mag * ctx.sin(angle) * (p + q)
                dy -= mag * ctx.sin(angle) * (q - p)
            rows.append((r, dx, dy))
    return rows


def direct(rows, nodes=72):
    """Finite quadrature for the difference and first derivatives of periodic potentials."""
    p = val(len(rows[0]) + 4) / 2
    volume = sum(t[0] for t in rows[0])
    check(abs(volume - sum(t[0] for t in rows[1])) < ctx.mpf("1e-100"))
    result = [ctx.zero] * 3
    grids = [[(ctx.exp(2 * r), x, y) for r, x, y in z] for z in rows]
    for u, w in grid(nodes):
        t = ctx.pi * ctx.exp(u)
        z = [ctx.zero] * 3
        for sign, weight in ((1, p * u + volume), (-1, -2 * u)):
            for side, values in zip((-1, 1), grids, strict=True):
                mag = side * ctx.exp(weight)
                a = b = ctx.zero
                for power, x, y in values:
                    v, d, _ = logtheta(t * power if sign > 0 else t / power)
                    mag *= v
                    a += x * d
                    b += y * d
                z[0] += mag
                z[1] += mag * sign * a
                z[2] += mag * sign * b
        for j in range(3):
            result[j] += z[j] * w
    return [-q / (32 * ctx.pi**4) for q in result]


def regular(q):
    n, m = q["n"], q["m"]
    d = val(q["delta"])
    t = d * val("0.95")
    y = val("0.10837")
    common = [(d * ctx.cos(i + 1), 0, 0) for i in range(n - m)]
    ring = [t * ctx.sin(y + 2 * ctx.pi * i / m) for i in range(m)]
    rows = [common + [(v * r, 0, 0) for r in ring] for v in (-1, 1)]
    value = direct(rows)[0] / (t**m * ctx.sin(m * y) * ctx.exp(sum(v[0] for v in common)))
    check(within(value, q["value"]))
    return ctx.nstr(value, 14)


def motion(z):
    w = z["motion"]
    src = z["input"]["source"]
    S = val(src["source"]["response"]) * 10**18
    G = src["source"]["gravity"]
    K = gamma(G) * mid(src["momentum_ev"]) ** 4 * 252
    l = mid(w["scale"])
    P = l * ctx.sqrt(S)
    x = val(src["initial"]["fast"][0]) / P
    y = val(src["initial"]["slow"][0]) / P
    rows = []
    for identifier in w["ids"]:
        model = next(candidates(Group(*z["scheme"]), 10, 2, identifier))[1]
        rows.append(shifted(model, l, x, y))
    f = direct(rows)
    g = direct(rows, 56)
    check(all(abs(a / b - 1) < ctx.mpf("1e-13") for a, b in zip(f, g, strict=True)))
    a, b, c = f
    signal = -K * S * (ctx.cos(x) * ctx.sin(y) * b + ctx.sin(x) * ctx.cos(y) * c)
    check(within(signal, w["initial"]["signal"]))
    norm = l * ctx.sqrt(val("1/5") - l * l / 4)
    value = a / (ctx.exp(-10 * l * l) * (norm * ctx.sin(2 * x)) ** 5 * ctx.sin(10 * y))
    check(within(value, w["law"]["value"]))
    dx = value * (b / a - 10 * ctx.cot(2 * x))
    dy = value * (c / a - 10 * ctx.cot(10 * y))
    check(max(abs(dx), abs(dy)) <= 2 * val(w["law"]["slope"]))
    return {
        k: ctx.nstr(v, 14)
        for k, v in zip(
            ("x", "y", "coefficient", "signal", "energy", "dx", "dy"),
            (x, y, value, signal, a, dx, dy),
            strict=True,
        )
    }


def audit(results):
    matched = {k: inspect(results[k]) for k in ("demo", "scan1", "flip0", "flip1", "fewer", "slow")}
    regulars = {k: regular(results[k]["law"]) for k in cases() if k != "demo"}
    orbits = {k: motion(results[k]) for k in ("late", "early")}
    check(results["reverse"]["motion"] == results["late"]["motion"])
    check(results["unfiltered"]["law"]["sign"] == 0 and results["eleven"]["law"]["sign"] == -1)
    for key, prefix in (("late", "all"), ("early", "early")):
        a, b = (results[prefix + "dual" + letter]["input"] for letter in "AB")
        check(a | {"pick": b["pick"]} == b)
        z = results[key]["motion"]
        check([a["pick"], b["pick"]] == z["ids"])
        check(z["initial"]["separated"])
        check(Q(z["signal_max"]) < Q("4.58e-11"))
    return {
        "comparisons": matched,
        "quotients": regulars,
        "orbits": orbits,
        "precision": ctx.dps,
        "nodes": [56, 72],
    }
