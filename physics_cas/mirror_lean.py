"""Rational witnesses and a specialised universal three-pair response theorem."""

from fractions import Fraction as Q

from . import mirror
from .campaign_lean import Certificates
from .synthesis_lean import _real

LEMMAS = tuple(
    "MirrorLaw." + name
    for name in (
        "enumerate",
        "classify",
        "blend",
        "wholeEdge",
        "chargeInterval",
        "larger",
        "harmonic",
        "fromSupport",
        "uniform",
        "every",
        "signs",
        "sourceGap",
        "pairGate",
        "twoSources",
    )
)


def finish(proof):
    return (
        "-- Exact arithmetic and the stated response model. Physical inputs are external.\n"
        "import PhysicsCAS.Mirror\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {lemma}\n" for lemma in LEMMAS)
    )


def certificate(report):
    r = mirror.audit(report)
    proof = Certificates()
    proof.number(f"{_real(r['selected'])} ≤ {_real(r['profiles'])}")
    for row in r["pairs"].values():
        if "witness" not in row:
            continue
        w = row["witness"]
        src, delta, e, ratio = [
            _real(Q(w[k])) for k in ("source", "contrast", "variation", "signed_ratio")
        ]
        proof.number(f"{e} ≠ 0")
        proof.number(f"2*{src}*{delta} = {ratio}*{e}")
        proof.number(f"|{ratio}| = {_real(Q(row['lower']))}")
    return "-- Witness checks. The general catalogue search is external.\n" + finish(proof)


def universal(floor, s, S, A, q, Q1, a):
    """Verify the bound for all gauge placements on up to three paired radii.
    The end points s,S,q,Q1 come from the specified affine nuclear correction.
    """
    proof = Certificates()
    fact = " ".join(map(_real, (floor, s, S, A, q, Q1, a)))
    proof.claim(
        f"MirrorLaw.Table {fact}",
        "intro d v h reg\n"
        "  have cases : (d = 5 ∧ v = -2 ∧ h = 7) ∨ (d = 5 ∧ v = -1 ∧ h = 8) ∨\n"
        "      (d = 5 ∧ v = 0 ∧ h = 9) ∨ (d = 5 ∧ v = 1 ∧ h = 10) ∨\n"
        "      (d = 5 ∧ v = 2 ∧ h = 11) ∨ (d = 10 ∧ v = -3 ∧ h = 12) := by\n"
        "    unfold MirrorLaw.Case at reg\n"
        "    omega\n"
        "  rcases cases with "
        + " | ".join(["⟨rfl,rfl,rfl⟩"] * 6)
        + " <;>\n    norm_num [MirrorLaw.Edge, MirrorLaw.Supports]",
    )
    r, s, S, A, q, Q1, a = map(_real, (floor, s, S, A, q, Q1, a))
    proof.claim(
        "∀ (i j k : Fin 3) (c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃ : Fin 4),\n"
        "   MirrorLaw.exponent i j k c₁ c₂ c₃ ≠ 0 →\n"
        "   ∀ K w x n z : ℝ, 5 ≤ K → 0 ≤ w → w ≤ 1 → 0 ≤ x → x ≤ 1 →\n"
        "   0 < n → n ≤ 3 → 0 ≤ z →\n"
        "   let D := K * MirrorLaw.exponent i j k c₁ c₂ c₃\n"
        "   let u := MirrorLaw.mix w (MirrorLaw.exponent i j k y₁ y₂ y₃) (MirrorLaw.exponent i j k l₁ l₂ l₃)\n"
        f"   let source := -(D*MirrorLaw.mix x {s} {S} + MirrorLaw.halfVolume i j k + u*{A}) / n\n"
        f"   let contrast := -(D*MirrorLaw.mix x {q} {Q1} - u*{a}) / n\n"
        f"   {r} * (|u|/n*z) ≤ 2*source*contrast*z",
        "intro i j k c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃ hc K w x n z hK hw hw' hx hx' hn hn' hz\n"
        "  have tab := check0\n"
        "  unfold claim0 at tab\n"
        "  exact MirrorLaw.every (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n"
        "    (by norm_num) (by norm_num) (by norm_num) tab i j k c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃\n"
        "    hc hK hw hw' hx hx' hn hn' hz",
    )
    return finish(proof).replace("maxHeartbeats 2500000", "maxHeartbeats 6000000")
