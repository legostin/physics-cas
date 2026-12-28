"""Emit exact rational side conditions of the signed transfer law."""

from fractions import Fraction as Q
from math import comb

from . import virial
from .campaign_lean import Certificates
from .evolve_lean import claim, rat
from .levels_models import number
from .mixing_bounds import rows

LEMMAS = ("EvolveLaw.gradient", "EvolveLaw.potential", "EvolveLaw.residual") + tuple(
    "VirialLaw." + k
    for k in [
        "quadratic",
        "schur",
        "noExit",
        "barrier",
        "reciprocal",
        "positivePower",
        "defect",
        "modeForce",
        "gradient",
        "first",
        "second",
        "norm",
        "acceleration",
        "speed",
        "curvature",
        "clockHessian",
        "cross",
        "modeSquare",
        "force",
        "convex",
        "secant",
        "endpoint",
        "middle",
        "variance",
        "spread",
        "contrast",
        "affine",
        "weight",
        "transfer",
        "envelope",
        "cosine",
        "amplitude",
        "difference",
        "freeze",
        "noise",
    ]
)


def fourth(x, y, d, p):
    terms = [f"{comb(4, i)}*{x}^{i}*{y}^{4 - i}*{rat(m)}" for i, m in enumerate(d)]
    return "(" + "+".join(terms) + f")/(12*{p})"


def guard(proof, g, *, offset=None):
    E, R = map(rat, (g["energy"], g["response"]))
    claim(proof, [f"0 < {E}", f"0 < {R}"])
    t = g["well"]
    if t["status"] == "global":
        claim(proof, [f"{rat(g['curvature'])}={E}"])
        return
    x, y = map(rat, t["limits"])
    low = g["lower"]
    p = rat(low["radius_sq"])
    claim(proof, [f"0 < {x}", f"0 < {y}", f"0 < {p}"])
    if t["status"] != "assumed":
        (a, _), b, (c, _) = low["matrix"]
        u, v = map(rat, t["kappa"])
        b = rat(max(abs(Q(s)) for s in b))
        level, cost = map(rat, (t["level"], t["defect"]))
        claim(
            proof,
            [
                f"{rat(a)}-{b}^2/{rat(c)}={u}",
                f"{rat(c)}-{b}^2/{rat(a)}={v}",
                f"{level} ≤ {x}^2*{u}",
                f"{level} ≤ {y}^2*{v}",
                f"{fourth(x, y, low['moments'], p)} ≤ {cost}",
            ],
        )
        if t["status"] == "open":
            claim(proof, [f"{level} ≤ {E}+{cost}"])
            return
        claim(proof, [f"{E}+{cost} < {level}"])
    left, right = g["corner"], g["upper"]
    scale = Q(g["divisor"])
    q = scale * Q(right["radius_sq"]) / Q(low["radius_sq"])
    claim(proof, [f"1 ≤ {rat(scale)}", f"{rat(scale)} ≤ {rat(q)}"])
    d = []
    for i, (a, b) in enumerate(zip(left["moments"], right["moments"], strict=True)):
        d.append(max(Q(a), Q(b) / q))
        claim(proof, [f"{rat(a)} ≤ {rat(d[i])}", f"{rat(b)} ≤ {rat(d[i])}*{rat(q)}"])
    for i in range(2):
        a, b = left["matrix"][2 * i][1], right["matrix"][2 * i][1]
        F, U = rat(g["force"][i]), rat(g["weighted_force"][i])
        claim(
            proof,
            [
                f"0 ≤ {U}",
                f"0 ≤ {F}",
                f"{E}*{rat(b)} ≤ {F}^2*{rat(scale)}",
                f"{E}*{rat(a)} ≤ {U}^2",
                f"{E}*{rat(b)} ≤ {U}^2*{rat(q)}",
            ],
        )
    fx, fy = map(rat, g["force"])
    ax, ay = map(rat, g["weighted_force"])
    ux, uy = map(rat, g["gradient"])
    w, m = map(rat, (g["quartic"], g["curvature"]))
    constant = "" if offset is None else "+" + rat(offset)
    v = rat(g["variation"])
    claim(
        proof,
        [
            f"{fourth(x, y, d, p)} ≤ {w}",
            f"2*{x}*({x}^2+3*{y}^2)/(3*{p}) ≤ {ux}",
            f"2*{y}*({y}^2+3*{x}^2)/(3*{p}) ≤ {uy}",
            f"{E}+2*{w}+{ux}*{ax}+{uy}*{ay}{constant} ≤ {m}",
            f"{E}+{x}*{fy}+{y}*{fx} ≤ {rat(g['clock'])}",
        ],
    )
    claim(
        proof,
        [
            f"({x}^2+{y}^2)/(2*{p}) ≤ {rat(g['loss'])}",
            f"0 ≤ {v}",
            f"({x}*{y}*({x}+{y}))^2*{E} ≤ ({v}*{p})^2",
            f"{x}*{y}*({x}^2+{y}^2)/(2*{p}) ≤ {rat(g['product'])}",
        ],
    )


def triple(proof, z, table, row):
    i, j, k = row["rows"]
    a, b, c = [table[v] for v in (i, j, k)]
    l, h, m, n, r, q = [t.t + sign * t.width for t in (a, b, c) for sign in (-1, 1)]
    u, v = rat(b.side * (b.y - a.y)), rat(b.side * (b.y - c.y))
    lo, hi = map(rat, row["weight"])
    gap = rat(row["gap"])
    claim(
        proof,
        [
            f"{rat(h)}<{rat(m)}",
            f"{rat(n)}<{rat(r)}",
            f"({rat(m)}-{rat(h)})/({rat(q)}-{rat(h)})={lo}",
            f"({rat(n)}-{rat(l)})/({rat(r)}-{rat(l)})={hi}",
            f"0 < {gap}",
            *[f"{gap} ≤ (1-{s})*{u}+{s}*{v}" for s in (lo, hi)],
        ],
    )
    t = rat(max(m, min(n, (l + q) / 2)))
    W = rat(row["spread"])
    mid = rat((l + q) / 2)
    term = (
        f"{rat(n)} ≤ {mid}"
        if n <= (l + q) / 2
        else f"{mid} ≤ {rat(m)}"
        if (l + q) / 2 <= m
        else f"{mid}={t}"
    )
    claim(proof, [term, f"({t}-{rat(l)})*({rat(q)}-{t})={W}"])
    g = z["guard"]
    M, P, R = map(rat, (g["curvature"], g["product"], g["response"]))
    e, d, f = map(rat, (row["exposure"], row["cosine"], row["minimum"]))
    if z["input"]["exposure"] == "same":
        claim(proof, [f"{e}=0"])
    else:
        x, y, w = map(rat, (a.width, b.width, c.width))
        claim(proof, [f"{rat(g['clock'])}*({y}^2+(1-{s})*{x}^2+{s}*{w}^2) ≤ {e}" for s in (lo, hi)])
    if Q(row["cosine"]) == 2 * Q(g["product"]):
        claim(proof, [f"2*{P}={d}"])
    else:
        loss = rat(g["loss"])
        claim(
            proof,
            [
                f"{loss} ≤ 1",
                f"{e} < {gap}",
                f"{loss}*({gap}-{e})+{rat(g['variation'])}*({rat(q)}-{rat(l)}) ≤ {d}",
            ],
        )
    claim(proof, [f"0 < {f}", f"{rat(row['sign'])}={b.side}*{rat(z['direction'])}"])
    bound = rat(row["trigger"])
    s = rat(z["charges"][-1]["s"])
    claim(
        proof,
        [
            f"{bound}<{gap}",
            f"{gap}-{bound}=2*{rat(row['clock_room'])}",
            f"{f}=2*{rat(row['gravity_room'])}",
        ],
    )
    if Q(row["trigger"]) == Q(row["exposure"]) + Q(z["charges"][-1]["s"]) * Q(g["curvature"]) * Q(
        row["spread"]
    ) / 2 + 2 * Q(g["product"]):
        claim(proof, [f"2*({bound}-{e}-2*{P})={s}*{M}*{W}"])
    else:
        loss, variation = map(rat, (g["loss"], g["variation"]))
        claim(
            proof,
            [
                f"{loss}<1",
                f"2*((1-{loss})*({bound}-{e})-{variation}*({rat(q)}-{rat(l)}))={s}*{M}*{W}",
            ],
        )
    for end in z["charges"]:
        s, delta = map(rat, (end["s"], end["delta"]))
        claim(proof, [f"{f} ≤ {delta}*(2*({gap}-{e}-{d})-{s}*{M}*{W})/{R}"])
    if "ceiling" in row:
        limits = {i: (number(a), number(b)) for i, a, b in z["input"]["readings"]}
        sign = row["sign"]
        a, c = [rat(min(sign * q for q in limits[n])) for n in (i, k)]
        b = rat(max(sign * q for q in limits[j]))
        limit = rat(row["ceiling"])
        claim(proof, [f"{b}-((1-{s})*{a}+{s}*{c}) ≤ {limit}" for s in (lo, hi)])
        if Q(row["ceiling"]) < Q(row["minimum"]):
            claim(proof, [f"{limit} < {f}"])


def certificate(report):
    z = virial.audit(report)
    proof = Certificates()
    proof.blocks.append("set_option maxRecDepth 10000")
    guard(proof, z["guard"])
    charges = [tuple(map(number, x)) for x in z["input"]["charges"]]
    for end in z["charges"]:
        s, d, D = map(rat, (end["s"], end["delta"], end["D"]))
        sign = rat(z["direction"])
        claim(proof, [f"0 < {s}", f"0 < {d}"])
        for q, a, v, h in charges:
            claim(
                proof,
                [f"{sign}*({rat(q)}*{D}-{rat(a)}) ≤ {s}", f"{d} ≤ {sign}*({rat(v)}*{D}-{rat(h)})"],
            )
    plan = z.get("plan", {})
    table = rows(z["input"]["data"])
    for row in plan.get("strongest", []):
        triple(proof, z, table, row)
    if "conflict" in plan:
        triple(proof, z, table, plan["conflict"])
    return (
        "-- Rational side conditions for a well and its displayed signed transfers.\n"
        "-- The spectral compiler, assembly of inequalities and data are external.\n"
        "import PhysicsCAS.Virial\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
