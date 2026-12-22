module

public import PhysicsCAS.Probes
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Mul

/-! Scale averages and their inverse on a normalized pole expansion. -/
@[expose] public section
noncomputable section
namespace ScaleLaw
open Set

/-- A primitive encoding the j-th average is unique including its endpoint at zero. -/
theorem unique {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 < x) (f a b : ℝ → ℝ)
    (ca : ContinuousOn (fun t => t^j * a t) (Icc 0 x))
    (cb : ContinuousOn (fun t => t^j * b t) (Icc 0 x))
    (ha : ∀ z ∈ Ico 0 x, HasDerivWithinAt (fun t => t^j * a t)
      (j * z^(j-1) * f z) (Ici z) z)
    (hb : ∀ z ∈ Ico 0 x, HasDerivWithinAt (fun t => t^j * b t)
      (j * z^(j-1) * f z) (Ici z) z) :
    a x = b x := by
  have e := eq_of_has_deriv_right_eq ha hb ca cb
    (by simp [zero_pow hj.ne']) x (right_mem_Icc.mpr hx.le)
  exact mul_left_cancel₀ (pow_ne_zero j hx.ne') e

def pole (c x : ℝ) (p : ℕ) := (1 / (1+c*x))^p

/-- One inverse step replaces each pole power by two adjacent powers. -/
theorem undo {j p : ℕ} (hj : 0 < j) {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z) :
    HasDerivAt (fun t => t^j * pole c t (p+1))
      ((j:ℝ) * z^(j-1) * ((1 - ((p:ℝ)+1)/j) * pole c z (p+1) +
        (((p:ℝ)+1)/j) * pole c z (p+2))) z := by
  have h : 1+c*z ≠ 0 := by positivity
  have j0 : (j:ℝ) ≠ 0 := by positivity
  have base := (hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id' z).const_mul c)
  have a := (hasDerivAt_const z (1:ℝ)).div base h
  have b := ((hasDerivAt_id' z).pow j).mul (a.pow (p+1))
  unfold pole
  convert b using 1
  simp only [Pi.pow_apply, Pi.add_apply, Pi.div_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, zero_add]
  have e : z^j = z^(j-1)*z := by rw [← pow_succ, Nat.sub_add_cancel hj]
  rw [e, pow_succ _ (p+1), pow_succ _ p]
  field_simp
  ring

theorem positiveStep {p j : ℝ} (hp : 0 ≤ p) (hj : 0 < j) (hle : p ≤ j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1-p/j)*a+(p/j)*b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hj).mpr hle)) ha)
    (mul_nonneg (div_nonneg hp hj.le) hb)

/-- Bernstein coefficients of the dual polynomial are checked on each subinterval. -/
theorem segment {l r x v : ℝ} (n : ℕ) (hlr : l < r)
    (control : ℝ → ℝ → ℝ)
    (hpos : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ control a b)
    (h : (r-l)^n * v = control (x-l) (r-x))
    (hx : l ≤ x) (hy : x ≤ r) : 0 ≤ v := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr hlr) n)
  rw [h]
  exact hpos _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)

theorem obstruction {y u : ℝ} (hy : 0 ≤ y) (hu : y ≤ u) (h : u < 0) : False :=
  (not_lt_of_ge (hy.trans hu)) h

/-- Each inverse power lies below its secant as a function of the
    inverse squared mass. No restriction on the number of poles. -/
theorem secant {c a b u : ℝ} (p : ℕ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hab : a < b) (hu : u ∈ Icc a b) :
    pole c u p ≤ (b-u)/(b-a)*pole c a p + (u-a)/(b-a)*pole c b p := by
  have hb : 0 < b := ha.trans_lt hab
  have e : (b-u)/(b-a)+(u-a)/(b-a) = 1 := by
    rw [← add_div, div_eq_iff (sub_pos.mpr hab).ne']
    ring
  have t := (convexOn_zpow (𝕜 := ℝ) (-(p:ℤ))).2
    (show 1+c*a ∈ Ioi (0:ℝ) from show 0 < 1+c*a by positivity)
    (show 1+c*b ∈ Ioi (0:ℝ) from show 0 < 1+c*b by positivity)
    (div_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hab.le))
    (div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hab.le)) e
  have w : (b-u)/(b-a)*(1+c*a)+(u-a)/(b-a)*(1+c*b) = 1+c*u := by
    have h := sub_pos.mpr hab
    field_simp
    ring
  simpa only [smul_eq_mul, w, zpow_neg, zpow_natCast, pole, one_div, inv_pow] using t

theorem cap {n : ℕ} (w u f : Fin n → ℝ) {α β m : ℝ}
    (h : ∀ i, f i ≤ α - β * u i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hm : m ≤ ∑ i, w i * u i) (hb : 0 ≤ β) :
    ∑ i, w i * f i ≤ α - β * m := by
  calc
    _ ≤ ∑ i, w i * (α - β * u i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = α - β * ∑ i, w i * u i := by
      simp_rw [mul_sub, mul_left_comm (w _) β, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hs, one_mul]
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hm hb) _

end ScaleLaw
