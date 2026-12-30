"""Compile mass, count, integral and form-factor elimination inequalities."""

from fractions import Fraction as Q

from . import sumrule
from .campaign_lean import Certificates
from .casimir_lean import facts
from .casimir_shells import PI, check
from .evolve_lean import rat
from .levels_models import number
from .sumrule_shells import multiplicities

LEMMAS = tuple(
    "SumRule." + s
    for s in (
        "conjugate",
        "localTerm",
        "gram",
        "ratio",
        "moment",
        "trace",
        "integerCut",
        "penalty",
        "combine",
        "kernelTangent",
        "kernelValue",
        "reciprocal",
        "primitive",
        "kernel",
        "band",
    )
)


def scalar(p, s, r):
    alpha = number(s["inverse_alpha"])
    amin, amax = map(number, s["electron_ev"])
    loop, F = map(rat, (r["vector_weight"], r["vp_weight"]))
    lo, hi = map(rat, r["kk_ev"])
    b = rat(number(s["stiffness"]))
    R = rat(r["mass_sq_ratio"])
    facts(
        p,
        [
            f"0 < {rat(amin)}",
            f"{rat(amin)} ≤ {rat(amax)}",
            f"{hi}^2 ≤ {rat(amin)}^2*{R}",
            f"0 < {b}",
            f"0 < {loop}",
            f"24*{loop}*{rat(alpha)}*{rat(PI.hi)} ≤ 5",
            f"0 ≤ {F}",
            f"{F}*72*25 = 5*({loop}*24)^2*{rat(number(s['vp_fraction']))}",
            f"{rat(r['uniform_first_sq_ev'])} ≤ {rat(amin)}^2+{b}*{lo}^2",
        ],
    )
    top = max((t["degree"] for t in r["frames"]), default=0)
    dims = multiplicities(r["axes"], top)
    for t in r["frames"]:
        k = t["degree"]
        c = rat(t["overlap"])
        facts(
            p,
            [
                f"{rat(t['cost'])} = {b}*{R}*{t['squares']}",
                f"{rat(t['loss'])} = 1+{R}*{k}",
                f"0 < {c}",
            ],
        )
        facts(p, [f"(1+{R}*{j})*{count} ≤ {c}" for j, count, _ in dims[k]])


def counts(p, frames, v, z, R):
    for c in v["charges"]:
        k = c["degree"]
        if not k:
            continue
        t = frames[k]
        D = rat(c["direct_max"])
        loss = rat(t["loss"])
        a = rat(t["cost"])
        C = rat(t["overlap"])
        prev = c["partners"] - 1
        L = f"((1-4*{z})*({t['count']}-{loss}*{D})-4*{z}*{a})"
        facts(p, [f"4*{z}<1", f"0 ≤ {D}", f"{prev} < {L}", f"{prev}*{C}*{D} < ({L}-{prev})^2"])
    j = v["isolated"]
    if j["degree"]:
        t = frames[j["degree"]]
        facts(
            p,
            [
                f"0 < (1-4*{z})",
                f"(1-4*{z})*{rat(t['loss'])}*{rat(j['direct_min'])} ≤ (1-4*{z})*{t['count']}-4*{z}*{rat(t['cost'])}",
            ],
        )
    for c in v["charges"]:
        v0 = Q(c["stiffness_min_empty"])
        if not v0:
            continue
        D = Q(c["direct_max"])
        t = max(
            (x for x in frames.values() if x["degree"] <= v["degree"]),
            key=lambda f: (f["count"] - D * Q(f["loss"])) / f["squares"],
        )
        facts(
            p,
            [
                f"4*{z}*{t['squares']}*{R}*{rat(v0)} ≤ (1-4*{z})*({t['count']}-{rat(t['loss'])}*{rat(D)})"
            ],
        )


def integral(p, frames, v, z, loop, F, tol):
    result = v["magnetic"]
    a = rat(result["lower"])
    if v["status"] == "excess":
        facts(p, [f"{tol} < {a}", f"{a}-{tol} = {rat(v['required_cancellation'])}"])
    if not result["bands"]:
        facts(p, [f"{a}=0"])
        return
    last = rat("1/4")
    for t in result["bands"]:
        f = frames[t["degree"]]
        x, y = map(rat, t["inverse_s"])
        j, u = map(rat, t["moments"])
        facts(
            p,
            [
                f"{z} ≤ {x}",
                f"{x} < {y}",
                f"{y} ≤ {last}",
                f"{j}={y}-{x}-({y}^2-{x}^2)/2",
                f"{u}=({y}^2-{x}^2)/2-({y}^3-{x}^3)/3",
                f"{rat(t['strength'])} = ({j}-4*{u})*{f['count']}-4*{u}*{rat(f['cost'])}",
                f"{rat(t['elastic'])}=({j}-4*{u})*{rat(f['loss'])}",
                f"{rat(t['variance'])}={j}*{rat(f['overlap'])}",
            ],
        )
        last = x

    def total(key):
        return "(" + "+".join(rat(t[key]) for t in result["bands"]) + ")"

    h = rat(result["young"])
    facts(
        p,
        [
            f"0 < {h}",
            f"{a}*(1+{h}) ≤ {F}*{total('strength')}",
            f"{F}*{total('variance')} ≤ 4*{h}*((1+{h})*{loop}-{F}*{total('elastic')})",
        ],
    )


def certificate(report):
    z = sumrule.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 7000000\nset_option maxRecDepth 16000")
    s = z["input"]
    tol = rat(number(s["tolerance"]))
    M = rat(number(s["electron_ev"][1]))
    for row in z["rows"]:
        scalar(p, s, row)
        F, loop, R = map(rat, (row["vp_weight"], row["vector_weight"], row["mass_sq_ratio"]))
        groups = {t["degree"]: t for t in row["frames"]}
        for w in row["windows"]:
            u = rat(w["inverse_s"])
            d = w["degree"]
            facts(p, [f"0 < {u}", f"{M}^2 ≤ {u}*{w['edge_ev']}^2", f"4*{d}*{R}*{u} ≤ 1"])
            check(
                all(
                    (t["degree"] or 0) <= d
                    for t in w["charges"] + [w["isolated"]] + w["magnetic"]["bands"]
                )
            )
            counts(p, groups, w, u, R)
            integral(p, groups, w, u, loop, F, tol)
    return (
        "-- Arithmetic on the compiled shell multiplicities and spectral intervals.\n"
        "-- Field content, spectral representation, SVD and enumeration are external.\n"
        "import PhysicsCAS.Sumrule\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
