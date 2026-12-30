"""Transfer the exponential theorem to the physical gap and check rational endpoints."""

from fractions import Fraction as Q
from math import factorial

from . import hessian
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat
from .mixing_cover import TAU_HI, TAU_LO
from .polygon_response import mode

LEMMAS = ("RadiativeLaw.symmetric", "Polygon.uniform") + tuple(
    "HessianLaw." + s
    for s in (
        "combined",
        "radicals",
        "separate",
        "isolated",
        "diagonal",
        "synthesis",
        "scale_mixed",
        "bound",
        "discriminant",
        "split",
        "gap",
        "angle_bound",
        "displacement",
    )
)


def formula(p, law):
    a, b = map(rat, law["d"])
    x, y = map(rat, law["K"])
    h, e = map(rat, (law["s_max"], law["exp"]))
    j = law["terms"] + 1
    f, t = map(rat, (law["finite"], law["tail"]))
    m, n = map(rat, law["gamma"])
    c, d = map(rat, law["coefficient"])
    u = [f"{rat(mode(5, k))}*({b}^{k - 1}+{rat((-1) ** k)}*{b})*{h}^{k - 5}" for k in range(5, j)]
    facts(
        p,
        [
            f"5≤{a} ∧ {a}≤{b} ∧ {b}≤7",
            f"0<{h} ∧ {h}≤{rat(Q(1, 10000))}",
            f"0<{x} ∧ 0<{m}",
            f"0<{c} ∧ {c}≤20*4^5*{x}*{m}",
            f"20*4^5*{y}*{n}*{e}≤{d}",
        ],
    )
    facts(
        p,
        [
            f"2*{j + 1}*{b}*{h}≤{j**2}",
            f"2*{j}^2*{b}^{j - 1}*{h}^{j - 5}={t}*{factorial(j)}",
            f"{f}+{t}≤{y}",
            "+".join(u) + f"={f}",
        ],
    )


def geometry(p, r):
    for q in r["rows"]:
        sep = q["separation"]
        x, y = map(rat, sep["last"])
        u, l = map(rat, (sep["floor"], r["height"]))
        facts(
            p,
            [
                f"{u}*{x} = -{y} ∧ {x}≠0",
                f"0<{u}",
                f"(1-5*{l}^2/4)*{u} {'>' if q['isolated'] else '≤'} (3*{l}/4)^2",
            ],
        )
        if z := q["witness"]:
            v = z["parts"]
            a, b = map(rat, v[0])
            if len(v) == 1:
                facts(p, [f"0<{b} ∧ {a}≠0"])
            else:
                c, d = map(rat, v[1])
                facts(p, [f"0<{b} ∧ 0<{d}", f"¬({a}*{c}≤0 ∧ {a}^2*{b}={c}^2*{d})"])


def point(p, r):
    u = r["example"]
    l, H, T = (rat(r["input"][k]) for k in ("scale", "matter_ev", "period"))
    h, t, c = map(rat, (TAU_HI, u["period_test"], r["law"]["coefficient"][0]))
    g, a = map(rat, (u["gap_lower"], u["upper_ev"]))
    facts(
        p,
        [
            f"0<{l} ∧ 0≤{H} ∧ 0<{T}",
            f"{g}={c}*{H}^4*{l}^8",
            f"{t}*{T}^2={h}^2",
            f"0<{a} ∧ {t}≤{c}*{l}^8*{a}^4",
            f"{g} {'>' if u['excluded'] else '≤'} {t}",
        ],
    )
    if u["fast_days"]:
        w = rat(u["fast_days"])
        facts(p, [f"0<{g} ∧ 0<{w}", f"{h}^2≤{g}*{w}^2"])


def window(p, w):
    formula(p, w["law"])
    _, l = map(rat, w["scale"])
    H = rat(w["matter_ev"])
    b = rat(max(abs(Q(t)) for t in w["paired"]))
    y = rat(min(abs(Q(t)) for t in w["difference"]))
    z = rat(max(abs(Q(t)) for t in w["mixed"]))
    facts(
        p,
        [
            f"{l}^8*{H}^4*{rat(w['law']['coefficient'][1])}≤2*{b}",
            f"{z}≤{b} ∧ 0<{y}",
            f"{z}^2≤{y}*{rat(w['change_max'])}",
        ],
    )
    if Q(w["sin2_max"]) < 1:
        facts(p, [f"2*{z}≤{y}*{rat(w['sin2_max'])}"])
    for k in ("fast", "slow"):
        a, c = map(rat, w[k])
        if w[k + "_days"]:
            x, y = map(rat, w[k + "_days"])
            facts(
                p,
                [
                    f"0<{a} ∧ {a}≤{c} ∧ 0<{x} ∧ {x}≤{y}",
                    f"{x}^2*{c}≤{rat(TAU_LO)}^2",
                    f"{rat(TAU_HI)}^2≤{y}^2*{a}",
                ],
            )


def certificate(report):
    r = hessian.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 8000000\nset_option maxRecDepth 24000")
    if r["counts"].get("fixed"):
        q = r["law"]
        a, k = map(Q, (q["d"][0], q["K"][0]))
        p.claim(
            f"HessianLaw.Gap {rat(a)} {rat(20 * 4**5 * k)}",
            "apply HessianLaw.gap\n  apply HessianLaw.bound (k:="
            + rat(k)
            + ")\n  · apply Polygon.uniform\n    decide +kernel\n  · decide +kernel",
        )
        formula(p, q)
        point(p, r)
    geometry(p, r)
    if (w := r.get("window")) and "sin2_max" in w:
        window(p, w)
    return (
        "-- With a fixed mixed entry the gap theorem uses the full exponential.\n"
        "-- Fourier profiles, identification of flat jets, shells and analytic tails are external.\n"
        "import PhysicsCAS.Hessian\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
