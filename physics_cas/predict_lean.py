"""Angular coverage, level cancellation and representative rational consequences."""

from fractions import Fraction as Q

from . import predict
from .campaign_lean import Certificates
from .levels_models import number
from .mixing_lean import real
from .predict_cover import directions, leaves, setup, unpack

LEMMAS = tuple(
    "PredictLaw." + s
    for s in (
        "change",
        "observed",
        "midpoint",
        "bisect",
        "offsets",
        "contrast",
        "bracket",
        "triangle",
        "cover",
        "affine",
    )
) + tuple(
    "MixingLaw." + s
    for s in (
        "schur",
        "chord",
        "endpoint",
        "speed",
        "velocity",
        "product",
        "box",
        "absorb",
        "separate",
    )
)


def scalar(proof, p, w):
    size = len(p.source)
    raw = [(r, g) for r, g in zip(p.source, w[:size], strict=True) if g]
    rec = [(r, g) for r, g in zip(p.target, w[size:], strict=True) if g]

    def zero(terms):
        expr = " + ".join(terms)
        if expr:
            proof.number(expr + " = 0")

    zero(real(x) for _, x in raw)
    zero(f"{real(x)}*{real(r.t)}" for r, x in raw)
    zero(real(x) for _, x in rec)
    if p.jump == 0:
        terms = [f"{real(x)}*{real(r.y)}" for r, x in raw + rec]
        terms.extend(
            f"-{real(abs(x) * r.width)}*{real(s)}"
            for rows, s in [(raw, p.speed), (rec, p.rate)]
            for r, x in rows
            if r.width
        )
        proof.number(" + ".join(terms) + " = " + real(p.make(w).bound))


def concrete(proof, spec, p):
    c = unpack(spec["certificate"], len(p.source) + len(p.target))
    n = c["sides"]
    seen = set()
    pts = directions(n)

    def normal(j):
        v = Q(2 * j, n) - 1
        return 2 * v / (1 + v * v), (1 - v * v) / (1 + v * v)

    for j in sorted({0, n // 2, n}):
        x, y = map(real, normal(j))
        proof.number(f"{x}^2+{y}^2=1")
        for u, v, h in pts[j : j + 2]:
            proof.number(f"{x}*{real(Q(u, h))}+{y}*{real(Q(v, h))}=1")
    for cell, _, i in leaves(p, n, c["tree"], len(c["weights"])):
        w = c["weights"][i]
        kind = (
            bool(any(w[len(p.source) :])),
            cell.arc != (0, n + 1),
            p.source != cell.problem.source,
        )
        if kind not in seen:
            seen.add(kind)
            scalar(proof, cell.problem, w)


def certificate(report):
    return from_checked(predict.audit(report))


def from_checked(r):
    """Render an already verified workflow result."""
    spec = r["input"]
    p, turn, _ = setup(spec)
    proof = Certificates()
    g, a, b, z = map(real, (turn.gap, turn.a, turn.b, turn.beta))
    proof.number(f"2*{g} = {a}*{b}*{z}")
    period = real(number(spec["source"]["law"]["period"]))
    for model in r["models"].values():
        if model.get("by") == "speed":
            proof.number(f"2*{real(model['speed'])} < {real(turn.p)}+{real(turn.q)}")
        if model.get("by") == "product":
            proof.number(f"{real(model['product'])}*{period}^2 < {real(model['ratio'])}")
    if "box" in p.model:
        k, P, T = real(p.model["ratio"]), real(p.model["product"]), period
        l, h, u, v = map(real, p.model["box"])
        proof.claim(
            f"∀ s t : ℝ, 1/{T} ≤ s → {k}*s ≤ t → s*t ≤ {P} → {l} ≤ s ∧ s ≤ {h} ∧ {u} ≤ t ∧ t ≤ {v}",
            "intro s t a b c\n  "
            f"have d := MixingLaw.box (T := {T}) (by norm_num) a (by norm_num) b c\n  "
            f"have f : {k}*s^2 ≤ {k}*{h}^2 := d.2.2.1.trans (by norm_num)\n  "
            f"exact ⟨le_trans (by norm_num) a, le_of_sq_le_sq "
            "(le_of_mul_le_mul_left f (by norm_num)) (by norm_num),\n    "
            "le_trans (by norm_num) d.1, d.2.1.trans (by norm_num)⟩",
        )
    if "certificate" in spec:
        concrete(proof, spec, p)
    if r["status"] == "counterexample":
        proof.number(f"{real(r['energy'][1])} ≤ {real(p.energy)}")
        for key in ("source", "target"):
            a, b = map(real, r[key]["inner"]["range"])
            t = real(r[key]["level"])
            proof.number(f"{a} ≤ {t} ∧ {t} ≤ {b}")
    if r["query"] == "change":
        s = real(spec["target"]["maximum"])
        proof.claim(
            f"∀ x y : ℝ, (¬∃ b : ℝ, 0 ≤ b+x ∧ b+y ≤ {s}) → {s} < y-x",
            "intro x y h\n  exact lt_of_not_ge (fun z => h (PredictLaw.change.mp z))",
        )
    return (
        "-- General transfer lemmas and representative scalar checks. The observations,\n"
        "-- construction of the domain, full tree and matrix tests are external.\n"
        "import PhysicsCAS.Predict\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
