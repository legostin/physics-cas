"""Translate elimination and reconstruction witnesses to polynomial identities."""

from . import paramfit as p
from .synthesis_lean import _real as R

LEMMAS = ("Generated.pivots",)


def polynomial(values):
    parts = []
    for degree, q in enumerate(values):
        if q == "0":
            continue
        parts.append(R(q) + (f" * k^{degree}" if degree else ""))
    return "(" + " + ".join(parts) + ")" if parts else "(0 : ℝ)"


def combine(terms):
    body = " + ".join(f"{v} * {h}" for v, h in terms if v != "(0 : ℝ)")
    return "linear_combination " + body if body else "ring"


def linear(row):
    return " + ".join(f"{R(x)} * w{i}" for i, x in enumerate(row) if x) or "(0 : ℝ)"


def certificate(row):
    p.audit(row)
    A, B = p.table(row["input"])
    g = polynomial(row["condition"])
    solutions = list(map(polynomial, row["solution"]))
    dual = row["dual"]
    w = " ".join(f"w{i}" for i in range(A.cols))
    domain = f"(k {w} : ℝ)"
    formula = " ∧\n    ".join(
        f"{linear(A.row(i))} = {polynomial(p.pack(b))}" for i, b in enumerate(B)
    )
    assumptions = ", ".join(f"h{i}" for i in range(A.rows))
    obtain = f"rcases h with ⟨{assumptions}⟩" if A.rows > 1 else "have h0 := h"
    necessary = combine((polynomial(p.pack(-p.unpack(y))), f"h{i}") for i, y in enumerate(dual))
    cand = ", ".join(solutions)
    holes = ", ".join(["?_"] * A.rows)
    goals = "\n".join(
        "    · " + combine([(polynomial(p.pack(-p.unpack(v))), "hk")]) for v in row["multipliers"]
    )
    # Each selected inverse row expresses one pivot variable as a function
    # of k and any free variables. Verify this even at repeated roots.
    equations, proofs = [], []
    if row["rank"]:
        cols, rows = row["columns"], row["rows"]
        block = A[rows, cols].inv()
        C = block * A[rows, :]
        for j, index in enumerate(cols):
            equations.append(linear(C.row(j)) + " = " + solutions[index])
            terms = [(R(q), f"h{i}") for i, q in zip(rows, block.row(j), strict=True) if q]
            coeff = p.combination(block.row(j), [p.unpack(row["multipliers"][i]) for i in rows])
            terms.append((polynomial(p.pack(coeff)), "hk"))
            proofs.append(combine(terms))
    else:
        equations = [g + " = 0"]
        proofs = ["exact hk"]
    pivot = " ∧\n    ".join(equations)
    if len(proofs) > 1:
        start = "refine ⟨" + ", ".join(["?_"] * len(proofs)) + "⟩\n  "
        prove = start + "\n  ".join("· " + v for v in proofs)
    else:
        prove = proofs[0]
    if len(B) == 1:
        goals = goals.replace("    · ", "    ")
        construction = f"refine ⟨{cand}, ?_⟩\n    unfold observations\n" + goals
    else:
        construction = (
            f"refine ⟨{cand}, ?_⟩\n    unfold observations\n    refine ⟨{holes}⟩\n" + goals
        )
    return f"""import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Generated
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def observations {domain} : Prop :=
    {formula}

theorem forces {domain} (h : observations k {w}) : {g} = 0 := by
  unfold observations at h
  {obtain}
  {necessary}

theorem constraints (k : ℝ) :
    (∃ {w} : ℝ, observations k {w}) ↔ {g} = 0 := by
  constructor
  · rintro ⟨{w.replace(" ", ", ")},h⟩
    exact forces _ {w} h
  · intro hk
    {construction}

theorem pivots {domain} (h : observations k {w}) :
    {pivot} := by
  have hk := forces _ {w} h
  unfold observations at h
  {obtain}
  {prove}

{sparse_proof(row, domain, w)}
end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
"""


def sparse_proof(row, domain, w):
    """The strongest drop when constant nonzero coordinates fill the minimum.

    A linear coordinate forces the unique candidate. Additional coordinates
    can only increase the support. No root-counting axiom is needed.
    """
    spec = row["sparse"]
    if not spec or len(spec["condition"]) != 2:
        return ""
    ps = [p.unpack(x) for x in row["solution"]]
    if sum(f.degree() == 0 for f in ps) != spec["minimum"]:
        return ""
    linear = next((i for i, f in enumerate(ps) if f.degree() == 1), None)
    if linear is None:
        return ""
    k0 = R(-p.unpack(spec["condition"]).TC())
    score = " +\n    ".join(f"(if w{i} = 0 then (0 : ℕ) else 1)" for i in range(len(ps)))
    v = polynomial(row["solution"][linear])
    h = ", ".join(f"a{i}" for i in range(len(ps)))
    get = f"rcases eqs with ⟨{h}⟩" if len(ps) > 1 else "have a0 := eqs"
    reduce = "\n  ".join(f"rw [one_mul] at a{i}" for i in range(len(ps)))
    fixed = {f: i for i, f in enumerate(ps) if f.degree() == 0}
    constant = "\n  ".join(
        f"have score{i} : (if {polynomial(row['solution'][i])}=0 then (0:ℕ) else 1)={0 if f.is_zero else 1} := by norm_num"
        for f, i in fixed.items()
    )
    scores = ", ".join(
        ["neq", "↓reduceIte", "hk", "iff_false", *(f"score{i}" for f, i in fixed.items())]
    )
    return f"""
noncomputable def support ({w} : ℝ) : ℕ :=
    {score}

theorem sparsest {domain} (h : observations k {w}) :
    {spec["minimum"]} ≤ support {w} ∧ (support {w} = {spec["minimum"]} ↔ k = {k0}) := by
  have eqs := pivots k {w} h
  {get}
  {reduce}
  unfold support
  rw [{h}]
  by_cases hk : k = {k0}
  · subst k
    norm_num
  have neq : {v} ≠ 0 := by
    intro eq
    apply hk
    linear_combination {R(1 / ps[linear].LC())} * eq
  {constant}
  simp only [{scores}]
  omega

#print axioms Generated.sparsest
"""
