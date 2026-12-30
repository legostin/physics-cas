"""Check arithmetic on printed values, separately from the fixed-path theorem."""

from fractions import Fraction as Q

from . import barrier
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = tuple(
    "Barrier." + k
    for k in (
        "positive",
        "equality",
        "control",
        "profile",
        "slack",
        "envelope",
        "turning",
        "sensitivity",
        "normal",
    )
)


def q(x):
    return rat(Q(x))


def relation(a, b):
    op = "=" if Q(a) == Q(b) else "<" if Q(a) < Q(b) else ">"
    return q(a) + op + q(b)


def stationary(p, row):
    facts(p, [f"0<{q(row[k])}" for k in ("volume", "transverse_min", "wall_curvature")])


def boundaries(p, row):
    stationary(p, row)
    x = row["threshold"]
    facts(
        p,
        [
            f"0<{q(x)}",
            relation(x, 1),
            f"0≤{q(row['share'])} ∧ {q(row['share'])}≤1",
            relation(row["bend"], 0),
        ],
    )


def certificate(report):
    r = barrier.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 16000000\nset_option maxRecDepth 24000")
    ref = r["reference"]
    for k in ("minimum", "saddle"):
        stationary(p, ref[k])
    a, b = ref["curvatures"]
    h = ref["quadratic"]
    facts(
        p,
        [
            f"0<{q(a)} ∧ {q(b)}<0",
            f"0<{q(ref['minimum_value'])}",
            f"1<{q(ref['relative'])}",
            f"{q(ref['linear'][0])}<0 ∧ {q(ref['linear'][1])}<0",
            f"{q(h[0][1])}={q(h[1][0])} ∧ 0<{q(h[0][1])}",
        ],
    )
    if r["status"] == "fold":
        boundaries(p, r["fold"])
        facts(p, [f"{q(r['forcing'])}<0 ∧ {q(r['cubic'])}<0", f"0<{q(r['normal_amplitude'])}"])
        prev = 1
        for row in r["pairs"]:
            u, v = row["volumes"]
            facts(p, [f"0<{q(row['height'])} ∧ {q(row['height'])}<{q(prev)}", f"{q(u)}<{q(v)}"])
            prev = row["height"]
        for t in r["trace"]:
            stationary(p, t)
        facts(p, [f"0<{q(r['trace'][0]['dt'])} ∧ {q(r['trace'][-1]['dt'])}<0"])
    elif r["status"] == "sampled":
        least = r["candidate"]
        boundaries(p, least)
        for item in r["curve"]:
            boundaries(p, item)
            facts(p, [relation(least["threshold"], item["threshold"])])
    elif r["status"] == "profile":
        a, b = r["peaks"]
        facts(p, [relation(a, b), relation(r["threshold"], 1)])
    else:
        for k in ("minimum", "saddle"):
            stationary(p, r[k])
        u, v, w, t = [r["response"][k] for k in ("bulk", "wall", "mixed", "total")]
        facts(p, [relation(x, 0) for x in (u, v, w, t)])
        facts(p, [relation(Q(u) + Q(v) + Q(w), Q(u) + Q(v)), f"0<{q(r['height_ratio'])}"])
    return (
        "-- Rational comparisons of printed diagnostics. No formal enclosure of floating-point data.\n"
        "import PhysicsCAS.Barrier\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
