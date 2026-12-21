"""Certify divergence identities with directional derivatives of affine jet probes."""

from functools import reduce

import sympy as sp

from .identities import Unresolved

THEOREM = "Generated.localBalance"


def _constraints(witness, render):
    """Schur elimination from the selected coefficient rows. No hidden division."""
    w = witness
    weights = [f"w{i + 1}" for i in range(w.matrix.cols)]
    free = [i for i in range(len(weights)) if i not in w.pivots]

    def linear(row, labels):
        return (
            " + ".join(f"{render(c)} * {a}" for c, a in zip(row, labels, strict=True) if c != 0)
            or "0"
        )

    conditions = [f"(h{i + 1} : {linear(r, weights)} = 0)" for i, r in enumerate(w.matrix.tolist())]
    det = render(w.determinant)
    relations = (-w.adjugate * w.matrix[:, free]).applyfunc(sp.expand)
    normalized = relations.applyfunc(lambda a: sp.cancel(a / w.determinant))
    cancel = all(not v.as_numer_denom()[1].free_symbols for v in normalized)
    if cancel:
        conditions.insert(0, f"(hne : {det} ≠ 0)")
        relations = normalized
    claims = []
    tactics = []
    for i, p in enumerate(w.pivots):
        lhs = weights[p] if cancel else f"{det} * {weights[p]}"
        rhs = linear(relations.row(i), [weights[j] for j in free])
        claims.append(f"{lhs} = {rhs}")
        cert = linear(w.adjugate.row(i), [f"h{k + 1}" for k in range(len(w.pivots))])
        last = i + 1 == len(w.pivots)
        prefix = "  " if last else "  constructor\n  · "
        indent = "\n  " if last else "\n    "
        step = "apply mul_left_cancel₀ hne" + indent if cancel else ""
        tactics.append(prefix + step + f"linear_combination {cert}")
    return f"""-- Necessary conditions from the selected coefficient rows of the reduced divergence.
-- The translation from the PDE to these rows is a separate symbolic computation.
theorem currentConstraints @BINDERS@ ({" ".join(weights)} : ℝ)
    {(chr(10) + "    ").join(conditions)} :
    {(" ∧" + chr(10) + "    ").join(claims)} := by
{chr(10).join(tactics)}
"""


def generate(run):
    jets = run.jets
    names = set()

    def render(e, axis=None):
        e = sp.sympify(e)
        if e.is_Symbol:
            names.add(str(e))
            name = f"p_{e}"
            if axis is not None:
                v = jets.shift[e, axis] if e in jets.active else sp.S.Zero
                return f"(probe {name} {render(v)})"
            return name
        if e.is_Rational:
            return f"({e} : ℝ)" if axis is None else f"(probe ({e}) 0)"
        if e.is_Pow and e.exp.is_Integer and e.exp >= 0:
            base = render(e.base, axis)
            return f"({base} ^ {e.exp})" if axis is None else f"(raised {base} {e.exp})"
        if e.is_Add or e.is_Mul:

            def join(a, b):
                if axis is None:
                    return f"({a} {'+' if e.is_Add else '*'} {b})"
                return f"({'plus' if e.is_Add else 'product'} {a} {b})"

            return reduce(join, (render(f, axis) for f in e.args))
        raise Unresolved("Lean требует полиномиальные тождества")

    def divergence(row):
        return " + ".join(f"{render(term, i)}.rate 0" for i, term in enumerate(row))

    claims = []
    for scalar, row in run.gauges:
        claims.append(f"{divergence(row)} = {render(scalar)}")
    for b in run.balances:
        for row, qs in zip(b.currents, b.multipliers, strict=True):
            rhs = " + ".join(
                f"{render(q)} * {render(e)}"
                for q, e in zip(qs, run.equations, strict=True)
                if q != 0
            )
            claims.append(f"{divergence(row)} = {rhs or '0'}")

    def binders():
        return "(" + " ".join("p_" + n for n in sorted(names)) + " : ℝ)" if names else ""

    binding = binders()
    proof = "  constructor\n  · check_divergence\n" * (len(claims) - 1) + "  check_divergence"
    constraints = audit = ""
    if run.witness:
        names.clear()
        constraints = _constraints(run.witness, render).replace("@BINDERS@", binders()) + "\n"
        audit = "\n#print axioms Generated.currentConstraints"
    return f"""-- Pointwise identities for arbitrary real field values and symmetric jets.
-- A probe changes every input along one axis at the corresponding jet rate.
import PhysicsCAS.Lab

open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def probe (x dx : ℝ) : Curve Set.univ :=
  ⟨fun t => x + t * dx, fun _ => dx, fun t _ => by
    have h := (hasDerivAt_id' t).mul_const dx
    rw [one_mul] at h
    exact h.const_add x⟩

local macro "check_divergence" : tactic =>
  `(tactic| (simp only [probe, product, plus, raised, zero_mul, add_zero, Nat.reduceSub, Nat.cast_ofNat] <;> ring1))

theorem localBalance {binding} :
    {(" ∧" + chr(10) + "    ").join(claims)} := by
{proof}

{constraints}end Generated

#print axioms {THEOREM}{audit}
"""
