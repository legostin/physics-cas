"""Lean checks on the real inequalities used to compile a frequency certificate."""

from fractions import Fraction as Q

from . import mixing
from .campaign_lean import Certificates
from .levels_models import number
from .mixing_bounds import hardest, limits, rows
from .mixing_cover import TAU_HI, TAU_LO
from .mixing_wave import Wave
from .synthesis_lean import _real

LEMMAS = tuple(
    "MixingLaw." + name
    for name in (
        "binary",
        "complete",
        "schur",
        "disk",
        "direction",
        "polygon",
        "chord",
        "endpoint",
        "speed",
        "velocity",
        "crossBound",
        "product",
        "box",
        "absorb",
        "separate",
        "spectral",
        "tangent",
    )
) + ("BudgetLaw.harmonicFamily", "HierarchyLaw.ratio")


def real(x):
    return _real(Q(x))


def checks(proof, r):
    spec = r["input"]
    turn = r["turn"]
    p, q, g, a, b, beta = (real(turn[k]) for k in ("p", "q", "gap", "a", "b", "curvature"))
    proof.number(f"{beta} * {a} * {b} = 2 * {g}")
    for v in r["models"].values():
        if v.get("by") == "speed":
            s = real(v["speed"])
            proof.claim(
                f"∀ d : ℝ, {p} ≤ d + {s} → {q} ≤ {s} - d → False",
                "intro d hp hq\n  linarith only [hp,hq]",
            )
    m = hardest(r["models"])
    if "ratio" not in m:
        return
    k, P, E = (real(m[key]) for key in ("ratio", "product", "energy"))
    T = real(number(spec["law"]["period"]))
    proof.number(f"(1+{k}^2)*{E} ≤ 2*{k}*{beta}")
    proof.number(f"{P}*{real(TAU_LO)}^2*({g}-{E}*{a}*{b}/2) = {E}")
    if "box" in m:
        lo, hi, c, d = map(real, m["box"])
        proof.claim(
            f"∀ u v : ℝ, 1/{T} ≤ u → {k}*u ≤ v → u*v ≤ {P} →\n    "
            f"{lo} ≤ u ∧ u ≤ {hi} ∧ {c} ≤ v ∧ v ≤ {d}",
            "intro u v h1 h2 h3\n  "
            f"have h := MixingLaw.box (T := {T}) (by norm_num) h1 (by norm_num) h2 h3\n  "
            f"have h4 : {k}*u^2 ≤ {k}*{hi}^2 := h.2.2.1.trans (by norm_num)\n  "
            f"exact ⟨le_trans (by norm_num) h1, le_of_sq_le_sq "
            "(le_of_mul_le_mul_left h4 (by norm_num)) (by norm_num),\n    "
            "le_trans (by norm_num) h.1, h.2.1.trans (by norm_num)⟩",
        )
    if "certificate" not in spec:
        return
    table = rows(spec["data"])
    for w, margin in zip(spec["certificate"]["weights"], r["cover"]["contrasts"], strict=True):
        active = [(x, row) for x, row in zip(w, table, strict=True) if x]
        proof.number(" + ".join(real(i) for i, _ in active) + " = 0")
        proof.number(" + ".join(f"{real(i)}*{real(z.t)}" for i, z in active) + " = 0")
        proof.number(f"0 < {real(margin)}")


def concrete(proof, r):
    spec = r["input"]
    w = Wave.load(spec["wave"])
    T, E = limits(spec["law"])
    proof.number(f"{real(w.m)}^2+{real(w.n)}^2 = 1")
    x, y, u, v = map(real, (*w.p, *w.q))
    z = real(r["energy"][1])
    proof.number(
        f"{real(TAU_HI)}^2*(({x}^2+{y}^2)/{real(w.slow)}^2+({u}^2+{v}^2)/{real(w.fast)}^2) = {z}"
    )
    if r["status"] not in ("refuted", "unresolved"):
        proof.number(f"{z} ≤ {real(E)} ∧ {real(w.slow)} ≤ {real(T)}")
    for series in r.get("rows", {}).values():
        for entry in series.values():
            if entry["status"] in ("some", "all"):
                proof.number("0 ≤ " + real(entry[entry["status"]]))
            elif entry["status"] == "refuted":
                proof.number("0 < " + real(entry["gap"]))


def certificate(report):
    r = mixing.audit(report)
    proof = Certificates()
    if r["mode"] == "cover":
        checks(proof, r)
    elif r["mode"] == "wave":
        concrete(proof, r)
    else:
        lower = Q(r["demand_squared"])
        e = Q(r["energy"])
        sign = "<" if lower > e**2 else "≥"
        proof.number(f"{real(e)}^2 {sign} {real(lower)}")
    return (
        "-- Real scalar consequences for a compiled test. Data, trigonometric intervals,\n"
        "-- subdivision and checking the individual integer matrices remain external.\n"
        "import PhysicsCAS.Mixing\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
