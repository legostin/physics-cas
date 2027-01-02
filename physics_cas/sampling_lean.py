"""Compile noise comparisons and counts into a standalone Lean statement."""

from fractions import Fraction as Q

from . import sampling
from .synthesis_lean import _real as R

PREFIX = "PolynomialProbe.Robust.Relative."
LEMMAS = tuple(
    PREFIX + t
    for t in (
        "sharp",
        "minimum",
        "maximum",
        "optimal",
        "exactForm",
        "budget",
        "failure",
        "formula",
        "active",
        "sinAbove",
        "sinBelow",
    )
) + (
    "PolynomialProbe.Robust.stableSampling",
    "PolynomialProbe.Robust.fewer",
    "PolynomialProbe.Robust.Arc.obstruction",
    "PolynomialProbe.Robust.mesh_shield",
)


def _proof(rec):
    less = rec["less"]
    mode = rec["method"]
    t = R(rec["ratio"])
    if mode == "known":
        ratio = Q(rec["ratio"])
        if ratio == 0:
            return "norm_num"
        key = "sixth" if ratio == Q(1, 6) else "half"
        return f"rewrite [{key}]\n  norm_num"
    if mode == "positive":
        return "exact positive (by norm_num) (by norm_num)"
    if mode == "angle":
        return (
            "exact (sin_order (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)"
            if less
            else "apply le_of_not_gt\n  rw [sin_order] <;> norm_num"
        )
    k, x = rec["k"], R(rec["x"])
    bound = "sinAbove" if less else "sinBelow"
    return (
        f"apply {bound} (r:={t}) (x:={x}) {k}\n"
        "  all_goals norm_num [sinePart,Finset.sum_range_succ]"
    )


def _bound(name, rec, d, rho, q=None):
    t = R(rec["ratio"])
    if q is None:
        label = f"threshold {d}"
        rw = f"threshold_eq,show 1/(2*({d}:ℕ):ℝ)={t} by norm_num"
    else:
        label = f"sin (π*gridAngle {d} {q})"
        rw = f"show gridAngle {d} {q}={t} by norm_num [gridAngle]"
    relation = f"{rho} < {label}" if rec["less"] else f"{label} ≤ {rho}"
    return f"private theorem {name} : {relation} := by\n  rewrite [{rw}]\n  " + _proof(rec)


def certificate(r):
    sampling.audit(r)
    if r["status"] == "precision_limited":
        raise ValueError(
            "Для числового доказательства не хватило точности. Можно задать точную долю π через angle."
        )
    d, mode, value, b = sampling.parse(r["input"])
    rho = R(value) if mode == "error" else f"sin (π*{R(value)})"
    parts = [
        """import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000""",
        _bound("boundary", r["boundary"], d, rho),
    ]
    if r["status"] == "impossible":
        statement = f"Aliases {d} ({rho})"
        proof = "failure (by decide) boundary"
    else:
        n = r["rounds"]
        parts += [
            _bound("previous", r["previous"], d, rho, n - 1),
            _bound("selected", r["selected"], d, rho, n),
        ]
        pos = "by norm_num" if mode == "error" else "nonnegative (by norm_num) (by norm_num)"
        lo, hi, m = r["lower"], r["upper"], r["homogeneous_minimum"]
        statement = f"Bounds {d} ({rho}) {lo} {hi} {m}"
        proof = f"budget (by decide) ({pos}) boundary {n - 1} previous selected (by decide) (by decide) (by decide)"
        if b is not None:
            claim = {
                "insufficient": f"{b} < {lo}",
                "sufficient": f"{hi} ≤ {b}",
                "gap": f"{lo} ≤ {b} ∧ {b} < {hi}",
            }[r["status"]]
            statement += " ∧ " + claim
            proof = "⟨" + proof + ", by decide⟩"
    parts.append("theorem constraints : " + statement + " :=\n  " + proof)
    parts.append(
        "end Generated\n\n#print axioms Generated.constraints\n"
        + "".join(f"#print axioms {t}\n" for t in LEMMAS)
    )
    return "\n\n".join(parts)
