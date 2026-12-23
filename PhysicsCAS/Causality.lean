module

public import PhysicsCAS.Extend

/-! Conditional algebra of trial waves for several gauge fields. -/

@[expose] public section
noncomputable section
namespace Causality

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The angular trial has components along the profile, along a boost and a
magnetic correction. Assume the contracted Ward and tangent identities. -/
theorem trial (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y z : E)
    (sym : ∀ i j, B i j = B j i) (xy : B x y = 0) (xz : B x z = 0)
    {pd qd bh bh' cost : ℝ} (tangent : B x x = qd - bh')
    (boost : B y y = bh - pd) (cross : B y z = qd - pd)
    (mag : B z z = -cost) :
    B (x+y-z) (x+y-z) = -(qd-pd+bh'-bh) - cost := by
  simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply]
  rw [sym y x, sym z x, sym z y, xy, xz, tangent, boost, cross, mag]
  ring

/-- At squared speed s, rescale the electric component of the amplitude by
the inverse speed. The boost and magnetic correction scale accordingly. -/
theorem scaledTrial (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y z : E)
    (sym : ∀ i j, B i j = B j i) (xy : B x y = 0) (xz : B x z = 0)
    {pd qd bh bh' cost s : ℝ} (tangent : B x x = qd - bh')
    (boost : B y y = s*bh - s*pd) (cross : B y z = qd - s*pd)
    (mag : B z z = -cost) :
    B (x+y-z) (x+y-z) = (s-1)*(pd+bh) - (qd-pd+bh'-bh) - cost := by
  rw [trial B x y z sym xy xz tangent boost cross mag]
  ring

theorem lower {value S slope cost : ℝ} (h : 0 < S) (kinetic : 0 ≤ cost)
    (law : value = ((1-slope/S)-1)*S+slope-cost) : value ≤ 0 := by
  rw [show ((1-slope/S)-1)*S = -slope by field_simp; ring] at law
  linarith

theorem slope {value slope cost : ℝ} (law : value = slope-cost)
    (causal : 0 ≤ value) (kinetic : 0 ≤ cost) :
    0 ≤ slope ∧ (slope = 0 → cost = 0) := by
  constructor
  · linarith
  · intro h
    linarith

/-- In the circle geometry the normalized electric flux varies while the
normalized sum is constant. Strict positivity on nonzero corrections suffices. -/
theorem circle {pd qd bh bh' A U t cost value : ℝ}
    (ht : 0 < t) (p : pd = A-t) (q : qd = A+t)
    (sum : pd+bh=U) (deriv : qd+bh'=U)
    (kinetic : qd ≠ pd → 0 < cost)
    (law : value = -(qd-pd+bh'-bh) - cost) : value < 0 := by
  have h := kinetic (by linarith)
  linarith

/-- Contract the two differentiated constitutive equations. -/
theorem path {w j mix qd bh' U : ℝ} (electric : w+mix=qd)
    (magnetic : -mix+j=bh') (sum : qd+bh'=U) : w+j=U := by
  linarith

/-- Cauchy in the fibre kinetic form, with R p = d. -/
theorem cauchy (R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p q : E)
    (pos : ∀ x, 0 ≤ R x x) (sym : R p q = R q p)
    (hp : 0 < R p p) : (R q p)^2 ≤ R q q * R p p := by
  have h := pos (R p p • q - R q p • p)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sym] at h
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem fibre {w j R A U t : ℝ} (ht : 2 < t) (ha : t < A)
    (hw : 0 < w) (hj : 0 ≤ j) (path : w+j=U) (budget : A+U ≤ 6)
    (gram : (A+t)^2 ≤ R*(A-t)) : 8*w < R := by
  have h := Extend.gap ht ha (show 0 < U by linarith) budget
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr ha.le)
  rw [← path] at h
  linarith [mul_nonneg hj (sub_nonneg.mpr ha.le)]

/-- Positive energy bounds the slope above. For the magnetic realization the
angular squared speed is exactly the ratio of the two stiffnesses. -/
theorem realization {S P w j : ℝ} (path : w+j=S-P)
    (energy : 0 < w+j) (causal : 0 ≤ P) :
    P < S ∧ 0 < (S-P)/S ∧ (S-P)/S ≤ 1 := by
  have hs : 0 < S := by linarith
  exact ⟨by linarith, div_pos (by linarith) hs, (div_le_one hs).mpr (by linarith)⟩

end Causality
