module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith

/-! A posteriori isolation of a zero in a closed ball.
The rounded Jacobian can be any continuous linear equivalence. -/
@[expose] public section
noncomputable section
namespace LocalInverse
open Set Metric Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {R k : ℝ}

omit [NormedSpace ℝ E] in
theorem fixed {g : E → E} (hr : 0 ≤ R) (hk : 0 ≤ k) (lt : k < 1)
    (move : ‖g 0‖ + k*R ≤ R)
    (lip : ∀ x ∈ closedBall (0:E) R, ∀ y ∈ closedBall (0:E) R, ‖g x - g y‖ ≤ k*‖x-y‖) :
    ∃! x, x ∈ closedBall (0:E) R ∧ g x = x := by
  have zero : (0:E) ∈ closedBall (0:E) R := mem_closedBall_self hr
  have keep : MapsTo g (closedBall (0:E) R) (closedBall (0:E) R) := by
    intro x hx
    have e := lip x hx 0 zero
    rw [sub_zero] at e
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    calc
      _ ≤ ‖g x - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
      _ ≤ k*R + ‖g 0‖ := add_le_add_left (e.trans (mul_le_mul_of_nonneg_left hx hk)) _
      _ ≤ R := by linarith
  let : Nonempty (closedBall (0:E) R) := ⟨⟨0,zero⟩⟩
  let : CompleteSpace (closedBall (0:E) R) := isClosed_closedBall.isComplete.completeSpace_coe
  let f := keep.restrict g _ _
  have con : ContractingWith ⟨k,hk⟩ f := by
    refine ⟨by exact_mod_cast lt,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (g x) (g y) ≤ k * dist (x:E) (y:E)
    rw [dist_eq_norm,dist_eq_norm]
    exact lip x x.property y y.property
  let z := con.fixedPoint f
  have hz : f z = z := con.fixedPoint_isFixedPt
  refine ⟨z,⟨z.property,congrArg Subtype.val hz⟩,?_⟩
  rintro x ⟨hx,e⟩
  have h : f ⟨x,hx⟩ = ⟨x,hx⟩ := Subtype.ext e
  exact congrArg Subtype.val (con.fixedPoint_unique h)

omit [CompleteSpace E] in
theorem nonsingular (J : E ≃L[ℝ] E) (H : E →L[ℝ] E) {B err : ℝ}
    (bound : ‖J.symm.toContinuousLinearMap‖ ≤ B)
    (close : ‖H-J.toContinuousLinearMap‖ ≤ err) (small : B*err < 1) :
    Injective H := by
  have hb := (norm_nonneg _).trans bound
  have zero (v : E) (e : H v = 0) : v = 0 := by
    have h : ‖J v‖ ≤ err * ‖v‖ := by
      simpa [e] using ((H-J.toContinuousLinearMap).le_of_opNorm_le close v)
    have i : ‖v‖ ≤ B * ‖J v‖ := by
      simpa using J.symm.toContinuousLinearMap.le_of_opNorm_le bound (J v)
    by_contra bad
    have o := mul_lt_mul_of_pos_right small (norm_pos_iff.mpr bad)
    linarith [mul_le_mul_of_nonneg_left h hb]
  intro x y same
  exact sub_eq_zero.mp (zero _ (by rw [map_sub,same,sub_self]))

theorem isolate (f : E → E) (df : E → E →L[ℝ] E) (J : E ≃L[ℝ] E)
    {B eps err L : ℝ}
    (hr : 0 ≤ R) (hk : 0 ≤ k) (lt : k < 1)
    (bound : ‖J.symm.toContinuousLinearMap‖ ≤ B) (base : ‖f 0‖ ≤ eps)
    (close : ‖df 0-J.toContinuousLinearMap‖ ≤ err)
    (d : ∀ x ∈ closedBall (0:E) R, HasFDerivAt f (df x) x)
    (swing : ∀ x ∈ closedBall (0:E) R, ‖df x-df 0‖ ≤ L*R)
    (small : B*(err+L*R) ≤ k) (move : B*eps+k*R ≤ R) :
    (∃! x, x ∈ closedBall (0:E) R ∧ f x = 0) ∧
    ∀ x ∈ closedBall (0:E) R, Injective (df x) := by
  have hb := (norm_nonneg _).trans bound
  have nearby (x) (hx : x ∈ closedBall (0:E) R) :
      ‖df x - J.toContinuousLinearMap‖ ≤ err+L*R := by
    calc
      _ ≤ ‖df x - df 0‖ + ‖df 0 - J.toContinuousLinearMap‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith [swing x hx]
  refine ⟨?_,fun x hx => nonsingular J _ bound (nearby x hx) (small.trans_lt lt)⟩
  let g := fun x => x - J.symm (f x)
  have e (x) : g x = x ↔ f x = 0 := by simp [g]
  have step : ‖g 0‖+k*R ≤ R := by
    have t := J.symm.toContinuousLinearMap.le_of_opNorm_le bound (f 0)
    change ‖J.symm (f 0)‖ ≤ _ at t
    simpa only [g,zero_sub,norm_neg] using
      ((add_le_add_left (t.trans (mul_le_mul_of_nonneg_left base hb)) (k*R)).trans move)
  have u : ∃! x, x ∈ closedBall (0:E) R ∧ g x = x := by
    apply fixed hr hk lt step
    intro x hx y hy
    have mv := (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f:=f) (φ:=J.toContinuousLinearMap) (fun t ht => (d t ht).hasFDerivWithinAt)
      nearby hy hx
    have eq : g x - g y = -J.symm (f x - f y - J (x-y)) := by
      simp only [g,map_sub,ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [eq,norm_neg]
    exact (J.symm.toContinuousLinearMap.le_of_opNorm_le bound _).trans
      ((mul_le_mul_of_nonneg_left mv hb).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right small (norm_nonneg _)))
  simpa only [e] using u

omit [CompleteSpace E] in
/-- A row and a column of the approximate inverse suffice to estimate
one entry of the true inverse. H v = e is the actual linear response. -/
theorem response (J : E ≃L[ℝ] E) (H : E →L[ℝ] E) (w : E →L[ℝ] ℝ) {v e : E}
    {B U V err : ℝ} (solve : H v = e)
    (norm : ‖J.symm.toContinuousLinearMap‖ ≤ B)
    (row : ‖w.comp J.symm.toContinuousLinearMap‖ ≤ U)
    (col : ‖J.symm e‖ ≤ V)
    (close : ‖H-J.toContinuousLinearMap‖ ≤ err) (small : B*err ≤ k) (lt : k < 1) :
    |w v - w (J.symm e)| ≤ U*V*err/(1-k) := by
  have hb := (norm_nonneg _).trans norm
  have hu := (norm_nonneg _).trans row
  have he := (norm_nonneg _).trans close
  have eq : J.symm ((H-J.toContinuousLinearMap) v) = J.symm e - v := by
    simp [solve]
  have hv : (1-k)*‖v‖ ≤ V := by
    have h := J.symm.toContinuousLinearMap.le_of_opNorm_le norm ((H-J.toContinuousLinearMap) v)
    change ‖J.symm _‖ ≤ _ at h
    rw [eq,norm_sub_rev] at h
    have z := h.trans (mul_le_mul_of_nonneg_left
      ((H-J.toContinuousLinearMap).le_of_opNorm_le close v) hb)
    have t := mul_le_mul_of_nonneg_right small (norm_nonneg v)
    linarith [norm_le_norm_sub_add v (J.symm e)]
  have a := (w.comp J.symm.toContinuousLinearMap).le_of_opNorm_le row ((H-J.toContinuousLinearMap) v)
  change ‖w (J.symm _)‖ ≤ _ at a
  rw [eq,map_sub,Real.norm_eq_abs,abs_sub_comm] at a
  apply le_trans (a.trans (mul_le_mul_of_nonneg_left
    ((H-J.toContinuousLinearMap).le_of_opNorm_le close v) hu))
  apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
  linarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hu he)]

end LocalInverse
