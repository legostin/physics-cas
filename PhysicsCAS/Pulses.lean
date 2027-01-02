module

public import PhysicsCAS.PulseSpectrum
public import PhysicsCAS.PulseStrength

/-! Scalar transfers for a train of interchangeable cells. -/
@[expose] public section
noncomputable section
namespace Pulse
open Polynomial Set

theorem atlas (f : Mat → Prop) (g : ℝ → ℝ)
    (rule : ∀ M, M.det=1 → -2<M.tr → M.tr<2 → (f M ↔ g M.tr=0))
    {t : ℝ} (l : -2<t) (r : t<2) (zero : g t=0)
    {h : ℝ → ℝ} (b : Bump h) (q : ℝ) :
    ∃ z A B, Pair h q z t A B ∧ f (B.mul A) ∧ f (A.mul B) := by
  obtain ⟨z,A,B,k⟩ := tune b q l.le r
  have m := (paired (b.piece _) (b.piece _) k.one k.two).det
  have n := (paired (b.piece _) (b.piece _) k.two k.one).det
  have a : (A.mul B).tr=t := (Mat.cyclic _ _).trans k.value
  exact ⟨z,A,B,k,(rule _ m (by rwa [k.value]) (by rwa [k.value])).mpr
      (by rwa [k.value]),(rule _ n (by rwa [a]) (by rwa [a])).mpr (by rwa [a])⟩

theorem degreeTerm (c : ℝ) {n d : ℕ} (h : n≤d) :
    (C c * (X : ℝ[X])^n).natDegree ≤ d :=
  (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans h)

theorem degreeSum {p q : ℝ[X]} {d : ℕ} (a : p.natDegree ≤ d) (b : q.natDegree ≤ d) :
    (p+q).natDegree ≤ d := (natDegree_add_le _ _).trans (max_le a b)

end Pulse
