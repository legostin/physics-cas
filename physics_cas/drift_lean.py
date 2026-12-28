"""Kernel checks for every frequency interval and the physical reduction."""

from dataclasses import replace
from fractions import Fraction as Q
from math import ceil, floor, lcm

from . import drift
from .campaign_lean import Certificates
from .casimir_lean import facts
from .casimir_shells import check
from .drift_bounds import angle
from .drift_cover import check_weights, sample
from .evolve_lean import rat
from .mixing_cover import TAU_HI, TAU_LO

LEMMAS = (
    "EvolveLaw.displacement",
    "VirialLaw.noExit",
    "VirialLaw.clockHessian",
    "VirialLaw.contrast",
    "ExposureLaw.chord",
    "ExposureLaw.taylor",
    "PendulumLaw.cap",
    "PendulumLaw.chebyshev",
) + tuple(
    "DriftLaw." + v
    for v in (
        "kernel",
        "driven",
        "antipodes",
        "phasor",
        "sharpen",
        "curvature",
        "direct",
        "softening",
        "drive",
        "quadratures",
        "cubicScale",
        "energyScale",
        "sign",
        "eliminate",
        "dual",
        "extendBand",
        "pair",
        "recenter",
        "cover",
    )
)


def sweep(p, table, test, cut):
    l, h = map(Q, cut["frequency"])
    b = Q(cut["slope"])
    s = cut["side"]
    _, A, R = drift.parse_band(test["band"])
    v = cut["cells"]
    ticks = [l] + [Q(r[0]) for r in v]
    unit = lcm(*(t.denominator for t in ticks))
    scale = lcm(*(t.time.denominator for t in table))
    for j in range(0, len(v), 24):
        data = []
        for i, (_, pairs, _) in enumerate(v[j : j + 24], j):
            g, k, dt = check_weights(table, ticks[i], A, R, b, s, pairs)
            check(g > k * (ticks[i + 1] - ticks[i]) and s * dt >= 0)
            prec = 10**14
            while floor(g * prec) * unit <= ceil(k * prec) * unit * (ticks[i + 1] - ticks[i]):
                prec *= 10
                check(prec <= 10**300)
            signed = [w * table[n].sign for n, w in pairs]
            moment = [
                int(w * table[n].time * scale * s) for (n, _), w in zip(pairs, signed, strict=True)
            ]

            def parts(nums, side):
                return "+".join(str(side * n) for n in nums if side * n > 0) or "0"

            cols = [
                str(int(unit * ticks[i + 1])),
                str(floor(g * prec) * unit),
                str(ceil(k * prec)),
                *(parts(a, i) for a in (signed, moment) for i in (1, -1)),
            ]
            data.append("⟨" + ", ".join(cols) + "⟩")
        rows = ",\n   ".join(data)
        start = int(ticks[j] * unit)
        end = int(ticks[j + len(data)] * unit)
        p.claim(f"DriftLaw.sweep {start} {end} [\n   {rows}] = true", "decide +kernel")
    if cut["status"] == "excluded":
        facts(
            p,
            [
                f"{rat(ticks[0])} = 1/{rat(test['band']['period'][1])}",
                f"{rat(ticks[-1])} = 1/{rat(test['band']['period'][0])}",
                f"{rat(ticks[-1])} = {rat(h)}",
            ],
        )


def pair(p, rows, A, b, v):
    x, y = map(rat, v["centers"])
    i, j = v["pair"]
    a, d = rat(rows[i].y), rat(rows[j].y)
    m = rat(v["margin"])
    facts(p, [f"{m} ≤ {a}-{d}-{rat(b)}*({x}-{y})-2*{rat(A)}"])
    if Q(v["margin"]) > 0:
        facts(p, [f"0 < {m}"])


def reduction(p, z, loose, slopes):
    C, S, E = map(rat, (z["curvature"], z["signal"], z["budget"]))
    for r in z["cases"]:
        if r["status"] != "bounded":
            continue
        n = r["frequency"]
        a = rat(r["original"][0])
        K = rat(r["strength"][0])
        h = rat(r["height"])
        e = rat(r["energy"])
        cap = rat(r["cap"])
        facts(p, [f"0 < {a}", f"{E}+4*{h}*{rat(r['tail'])}*{cap}^6 ≤ {e}"])
        for k in ("slow", "fast"):
            t = r[k]
            q, u, m, d = map(rat, (t["q"], t["angle"], t["efficiency"], t["cubic"]))
            facts(
                p,
                [
                    f"0 < {m}",
                    f"{q} < 4",
                    f"{q} ≤ {u}*{m}",
                    f"{m} ≤ 1-{rat(angle(Q(t['q'])))}/12",
                    f"{n}^2*{e}^2*{q} ≤ {d}^2*{m}^3",
                ],
            )
            if k == "slow":
                R, G, B, F, W = map(
                    rat, (t["residual"], t["drive"], t["balance"], t["frequency_fourth"], t["gap"])
                )
                facts(
                    p,
                    [
                        f"{e}+{G}+{W} ≤ {C}",
                        f"{rat(t['coarse'])} < 2",
                        f"{n}*{e} ≤ ({C}-{e}-{G})*{rat(t['coarse'])}",
                        f"({n}*{e})^2 ≤ {q}*(({C}-{e}-{G})^2+({n}*{e})^2/4)",
                        f"0 < {B}",
                        f"{B} ≤ 1-{u}/8",
                        f"{n}^4*{K}*{a}*{e}*{B}^2 ≥ {F}*{S}*{q}",
                        f"{rat(TAU_HI)}^4 ≤ {F}*{rat(t['period'])}^4",
                        f"{e}+{G}+{d}*(1/24+{u}/120+2/(3*{n}^2)) ≤ {R}",
                    ],
                )
            else:
                B = m
                facts(p, [f"{e}+{d}*(1/6+2/(3*{n}^2))+{rat(t['drive'])} ≤ {rat(t['residual'])}"])
            facts(p, [f"{S}*{e} ≤ {rat(t['amplitude'])}^2*{K}*{a}*{n}^2*min {B} {m}"])
        if z.get("short"):
            t = r["fast"]
            x = rat(t["ratio"])
            facts(
                p,
                [
                    (
                        f"{rat(t['direct'])}*({rat(z['short']['period'])}/{rat(TAU_LO)})^2 + "
                        f"{rat(t['peak'])}/({K}*{a}*{n}^2*{cap}^2) ≤ {x}"
                    ),
                    f"{rat(TAU_HI)}*{x}/4 ≤ {rat(z['short']['amplitude'])}",
                ],
            )
    for key in ("high", "short"):
        if z.get(key):
            for b, v in zip(slopes, z[key]["bounds"], strict=True):
                pair(p, loose, z[key]["amplitude"], b, v)


def certificate(report):
    r = drift.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxRecDepth 16000")
    rows, slopes, anchors, step, _, jump = drift.setup(r["input"])
    loose = tuple(replace(t, y=t.y - t.side * jump / 2) for t in rows)
    points = sample(loose, anchors, step)
    facts(p, [f"{rat(slopes[0])} < {rat(slopes[1])}", f"0 ≤ {rat(jump)}"])
    if "reduction" in r:
        reduction(p, r["reduction"], loose, slopes)
    for test in r.get("tests", []):
        for cut in test["cuts"]:
            if "amplitude_test" in cut:
                pair(p, loose, test["band"]["amplitude"], cut["slope"], cut["amplitude_test"])
            else:
                sweep(p, points, test, cut)
    return (
        "-- Arithmetic of every covered interval, moment signs and trajectory limits.\n"
        "-- Input reduction, spectrum and the compiled trigonometric bounds are external.\n"
        "import PhysicsCAS.Drift\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
