"""Certify endpoints for separated lattice sums and the forced two-mode comparison."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod

from . import twins
from .campaign_lean import Certificates
from .casimir_lean import facts
from .evolve_lean import rat

LEMMAS = ("RadiativeLaw.symmetric", "CasimirLaw.degree") + tuple(
    "TwinLaw." + t
    for t in (
        "cosine",
        "sine",
        "cancel",
        "selected",
        "fifth",
        "low",
        "first",
        "witness",
        "factor",
        "quotient_le",
        "diff_quotient",
        "tail",
        "zeros",
        "positive",
        "compare",
        "sixth",
        "signal",
        "weight",
        "weighted",
    )
)


def bound(p, t, n, m, delta):
    j = t["start"]
    z = t["tilt"]
    x, c, e, b, a, w, h = [
        rat(t[k]) for k in ("radius", "growth", "exp", "majorant", "mass", "filter", "value")
    ]
    facts(
        p,
        [
            f"1≤{z}",
            f"2*{z}*{c}={z * z + 1}",
            f"{w}*{z}^({m}:ℕ)={2 if z > 1 else 1}",
            f"4*{delta}*{c}≤{x}",
            f"1<{e} ∧ {e}<2",
            f"0<{b} ∧ 1≤{b}^2*(2-{e})^{n + 4}",
        ],
    )
    facts(p, [f"{2 * j}*{a}*{b}*{w}*{c}^{j}*{delta}^{j - m}≤{m}*{x}^{j}*{h}"])


def sign(p, q):
    n, m = q["n"], q["m"]
    d = rat(q["delta"])
    facts(p, [f"0<{d}", f"{m}%2=1 ∧ {m}≤{n}", f"{n}≤{q['cut']} ∧ {q['depth']}<{m}"])
    for k in ("near", "far", "varying"):
        bound(p, q[k], n, m, d)
    near, far, vary = [rat(q[k]["value"]) for k in ("near", "far", "varying")]
    err = [near, far]
    rate = [f"{2 * (q['depth'] + 1)}*{near}", f"2*{vary}"]
    for t in q["layers"]:
        k = t["degree"]
        *v, j = t["parts"]
        a, b = map(rat, t["raw"])
        l, h = map(rat, t["term"])
        num = (
            (-1) ** ((m - 1) // 2)
            * m
            * comb(j, (j - m) // 2)
            * prod(n - m if i % 2 else n for i in v)
        )
        den = 2 ** (j - 2) * prod(factorial(t) for t in Counter(v).values())
        factor = rat(Q(num, den))
        if num < 0:
            a, b = b, a
        facts(p, [f"{a}*{factor}={l} ∧ {b}*{factor}={h}"])
        if k > m:
            w = rat(max(abs(Q(t["term"][0])), abs(Q(t["term"][1]))))
            err.append(f"{w}*{d}^{k - m}")
            rate.append(f"{k - m}*{w}*{d}^{k - m}")
    a, b = map(rat, q["base"])
    lo, hi = map(rat, q["prefactor"])
    u, v = map(rat, q["value"])
    e, j, s = map(rat, (q["error"], q["rate"], q["slope"]))
    facts(p, ["+".join(err) + f"≤{e}", "+".join(rate) + f"≤{j}", f"{hi}*{j}≤{s}"])
    for t in (f"({a}-{e})", f"({b}+{e})"):
        for x in (lo, hi):
            facts(p, [f"{u} ≤ -{x}*{t} ∧ -{x}*{t} ≤ {v}"])
    facts(p, [{1: f"0<{u}", -1: f"{v}<0", 0: f"{u}≤0 ∧ 0≤{v}"}[q["sign"]]])


def transfer(p, z):
    if "law" not in z:
        return
    sign(p, z["law"])
    u, v, w = map(rat, z["lipschitz"])
    s, t = map(rat, z["kernels"])
    a, b = map(rat, z["forcing"])
    d = rat(z["det"])
    facts(p, [f"0≤{s} ∧ 0≤{t} ∧ 0≤{v}", f"{d}=(1-{s}*{u})*(1-{t}*{w})-{s}*{t}*{v}^2"])
    i, j = map(rat, z["initial"]["signal"])
    if z["initial"]["separated"]:
        facts(p, [f"0<{i}*{j} ∧ {i}≤{j}"])
    if z["status"] != "bounded":
        return
    x, y = map(rat, z["fields"])
    P, U, h = map(rat, (z["radius"][1], z["tube"], z["signal_max"]))
    facts(
        p,
        [
            f"0<{d} ∧ {s}*{u}<1 ∧ {t}*{w}<1",
            f"0≤{x} ∧ 0≤{y}",
            f"{s}*({a}*(1-{t}*{w})+{t}*{v}*{b})≤{d}*{x}",
            f"{t}*({b}*(1-{s}*{u})+{s}*{v}*{a})≤{d}*{y}",
            f"{P}*{x}+{U}*{y}≤{h}",
        ],
    )


def certificate(report):
    r = twins.audit(report)
    p = Certificates()
    p.blocks.append("set_option maxHeartbeats 10000000\nset_option maxRecDepth 24000")
    if "catalogue" in r:
        z = r["catalogue"]
        n = len(z["samples"])
        total = sum(z["mismatch"].values()) + len(z["twins"])
        facts(p, [f"2*{total}+{n}={n}^2"])
        if any(a["degree"] for a in z["twins"]):
            p.claim(
                "∀ b x y : ℝ, TwinLaw.power (b * Real.sin (2*x)) (2*y) 5 -\n"
                "    TwinLaw.power (-(b * Real.sin (2*x))) (2*y) 5 =\n"
                "    (5/8)*b^5*Real.sin (2*x)^5*Real.sin (10*y)",
                "exact TwinLaw.witness",
            )
    sign(p, r["law"])
    if "motion" in r:
        transfer(p, r["motion"])
    return (
        "-- The phase search, Taylor expansion, analytic majorants and trajectory kernels are external.\n"
        "-- Check the pentagon identity, rational endpoints and consequences of the comparison.\n"
        "import PhysicsCAS.Twins\n"
        + p.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
