module

public import PhysicsCAS.Structure
public import Mathlib.Analysis.Calculus.MeanValue

/-! Partial observations, common denominators and the integral transform
    on the generators of decreasing convex responses. -/
@[expose] public section
noncomputable section
namespace Probes
open Set Filter

theorem clear {x lo hi d e : ℝ} (hd : 0 < d) :
    (lo ≤ x/d + e ∧ x/d + e ≤ hi) ↔
    (lo*d ≤ x+e*d ∧ x+e*d ≤ hi*d) := by
  have h : ∀ u v : ℝ, u ≤ v ↔ u*d ≤ v*d :=
    fun _ _ => (mul_le_mul_iff_of_pos_right hd).symm
  rw [h lo (x/d+e), h (x/d+e) hi, add_mul, div_mul_cancel₀ _ hd.ne']

theorem shared {b d : ℝ} (hb : b ∈ Icc (-1:ℝ) 1) (hd : 0 ≤ d) :
    b*d ∈ Icc (-d) d := by
  exact ⟨by simpa using mul_le_mul_of_nonneg_right hb.1 hd,
         by simpa using mul_le_mul_of_nonneg_right hb.2 hd⟩

def response (h z : ℝ) := if h ≤ z then 0 else 1-z/h
def primitive (h z : ℝ) := if h ≤ z then h/2 else z-z*z/(2*h)

theorem hinge {h : ℝ} (hh : 0 < h) (z : ℝ) :
    HasDerivWithinAt (primitive h) (response h z) (Ici z) z := by
  by_cases hz : h ≤ z
  · simp only [response, ite_eq_left hz]
    refine (hasDerivAt_const z (h/2)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ite_eq_left (hz.trans hy)
    · exact ite_eq_left hz
  · simp only [response, ite_eq_right hz]
    have hi := hasDerivAt_id' z
    have base := hi.sub ((hi.mul hi).div_const (2*h))
    apply HasDerivAt.hasDerivWithinAt
    have e : 1-z/h = 1-(1*z+z*1)/(2*h) := by field_simp; ring
    rw [e]
    refine base.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (not_le.mp hz)] with y hy
    exact ite_eq_right (not_le.mpr hy)

/-- A regular solution of (z A)' = F on a hinge is determined everywhere
    by F. This includes the corner and needs no differentiability of F. -/
theorem average {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (A : ℝ → ℝ)
    (hc : ContinuousOn (fun z => z*A z) (Icc 0 x))
    (hd : ∀ z ∈ Ico 0 x, HasDerivWithinAt (fun t => t*A t) (response h z) (Ici z) z) :
    A x = primitive h x / x := by
  have hp : Continuous (primitive h) := by
    unfold primitive
    refine Continuous.if_le continuous_const (by fun_prop) continuous_const continuous_id ?_
    intro z hz
    change h = z at hz
    subst z
    field_simp
    ring
  have e := eq_of_has_deriv_right_eq hd (fun z _ => hinge hh z)
    hc hp.continuousOn (by simp [primitive, not_le.mpr hh]) x (right_mem_Icc.mpr hx.le)
  exact (eq_div_iff hx.ne').mpr ((mul_comm _ _).trans e)

/-- A certificate valid for each generator lifts to every finite mixture. -/
theorem mixture {n : ℕ} (c y : Fin n → ℝ) (u : ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, y i ≤ u) (hn : ∑ i, c i = 1) :
    ∑ i, c i*y i ≤ u := by
  calc
    _ ≤ ∑ i, c i*u := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hc i)
    _ = u := by rw [← Finset.sum_mul, hn, one_mul]

/-- Nonnegative Bernstein coefficients on a closed segment. -/
theorem segment {a b c l r t : ℝ} (hlt : l ≤ t) (htr : t ≤ r) (hlr : l < r)
    (hl : 0 ≤ a*l*l+b*l+c) (hm : 0 ≤ 2*a*l*r+b*(l+r)+2*c)
    (hr : 0 ≤ a*r*r+b*r+c) : 0 ≤ a*t*t+b*t+c := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (sub_pos.mpr hlr))
  have e := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (r-t)) hl)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr hlt)) hm))
    (mul_nonneg (sq_nonneg (t-l)) hr)
  linarith only [e]

theorem unitPower {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (i : ℕ) :
    a^i ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg ha.1 i, pow_le_one₀ ha.1 ha.2⟩

theorem unitProduct {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a*b ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem monomial {a b c : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (i j k : ℕ) :
    0 ≤ a^i*b^j*c^k ∧ a^i*b^j*c^k ≤ 1 :=
  unitProduct (unitProduct (unitPower ha i) (unitPower hb j)) (unitPower hc k)

theorem incompatible {x u v y k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 < x*v-y*u) (h₁ : x ≤ k*u) (h₂ : k*v ≤ y) : False := by
  have left := mul_le_mul_of_nonneg_right h₁ hv
  have right := mul_le_mul_of_nonneg_right h₂ hu
  linarith only [h, left, right]

theorem shape {k l t : ℝ} (hk : -1 ≤ k) (hl : l ≤ 1) (hkl : k-l ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ 1+k-2*(k+l)*t+3*l*t^2 := by
  have a := mul_nonneg (show 0 ≤ 1+k by linarith) (sq_nonneg (1-t))
  have b := mul_nonneg (sub_nonneg.mpr hl)
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have c := mul_nonneg (show 0 ≤ 1-k+l by linarith) (sq_nonneg t)
  linarith only [a, b, c]

end Probes
