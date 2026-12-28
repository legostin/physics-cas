module

public import PhysicsCAS.Casimir
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! Spectral selection of orthogonal wave pairs. -/
@[expose] public section
noncomputable section
namespace RadiativeLaw
open Real Finset
set_option maxHeartbeats 1600000

section Moments
open MvPolynomial
variable {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℝ R]

/-- Equality of the first power sums forces equality of the elementary
symmetric polynomials. The range may include nilpotents, e.g. jets. -/
theorem elementary (f g : MvPolynomial σ ℝ →ₐ[ℝ] R)
    (h : ∀ i, 1 ≤ i → i ≤ Fintype.card σ → f (psum σ ℝ i) = g (psum σ ℝ i))
    (k : ℕ) (hk : k ≤ Fintype.card σ) :
    f (esymm σ ℝ k) = g (esymm σ ℝ k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hz : k = 0
    · simp [hz]
    have p : f (k * esymm σ ℝ k) = g (k * esymm σ ℝ k) := by
      rw [mul_esymm_eq_sum]
      simp only [map_mul, map_pow, map_neg, map_one, map_sum]
      congr 1
      apply sum_congr rfl
      intro a ha
      obtain ⟨ha, ha'⟩ := mem_filter.mp ha
      have hsum := Finset.mem_antidiagonal.mp ha
      rw [ih a.1 ha' (by omega), h a.2 (by omega) (by omega)]
    simp only [map_mul, map_natCast] at p
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hz : (k : ℝ) ≠ 0)
      |>.map (algebraMap ℝ R)).mul_left_cancel (by simpa using p)

/-- The finite test applies to every symmetric polynomial of the radii. -/
theorem symmetric (f g : MvPolynomial σ ℝ →ₐ[ℝ] R)
    (h : ∀ i, 1 ≤ i → i ≤ Fintype.card σ → f (psum σ ℝ i) = g (psum σ ℝ i))
    {P : MvPolynomial σ ℝ} (hp : P.IsSymmetric) : f P = g P := by
  let n := Fintype.card σ
  let s : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
    aeval (fun i : Fin n ↦ esymm σ ℝ (i + 1))
  have eq : f.comp s = g.comp s := by
    ext i
    simp only [AlgHom.comp_apply, s, aeval_X]
    exact elementary f g h _ (Nat.succ_le_of_lt i.isLt)
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective ℝ (le_refl n) (σ := σ) ⟨P, hp⟩
  have e : s q = P := by
    have m := congrArg Subtype.val hq
    rw [esymmAlgHom_apply] at m
    exact m
  rw [← e]
  exact DFunLike.congr_fun eq q

end Moments

theorem metric (a b x y : ℝ) :
    (a*x+b*y)^2 + (-b*x+a*y)^2 = (a^2+b^2)*(x^2+y^2) := by ring

def form (a b c u v x y : ℝ) : ℝ := a*u*x+b*(u*y+v*x)+c*v*y

theorem determinant (a b c u v x y : ℝ) :
    form a b c u v u v * form a b c x y x y - form a b c u v x y ^ 2 =
      (u*y-v*x)^2 * (a*c-b^2) := by
  unfold form
  ring

theorem difference (a b c : ℝ) :
    form a b c 1 1 1 1 - form a b c (-1) 1 (-1) 1 = form a b c 2 0 0 2 := by
  unfold form
  ring

theorem axes (a b c : ℝ) :
    form a b c 1 1 (-1) 1 = c-a := by unfold form; ring

theorem mixedBound {s x y : ℝ} (hx : |x| ≤ s) (hy : |y| ≤ s) :
    |x*y| ≤ s^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

theorem hierarchy {x a b c r : ℝ}
    (pos : 0 < x) (ha : 0 < a) (hc : 0 < c) (hr : 1 ≤ r)
    (low : 4*r^2*c*x ≤ a) :
    4*((a*x^4)*(c*x^5)-b^2)*(r^2-1) ≤ (a*x^4-c*x^5)^2 := by
  apply CasimirLaw.passes (by positivity) (by positivity) hr
  convert mul_le_mul_of_nonneg_right low (show 0 ≤ x^4 by positivity) using 1
  ring

/-- Replace an adjacent transverse mode by its value on the closer axis.
The same estimate applies to y-x by symmetry. -/
theorem near (x y : ℝ) {s : ℝ} (hs : s^2 = 1) (h : 0 ≤ s*cos x) :
    |sin (y+x) - s*sin y| ≤ 2*|sin x| := by
  have a : |s| = 1 := by
    rcases sq_eq_one_iff.mp hs with a | a <;> simp [a]
  have b : s*cos x ≤ 1 := by
    calc
      _ ≤ |s*cos x| := le_abs_self _
      _ ≤ 1 := by rw [abs_mul, a, one_mul]; exact abs_cos_le_one _
  have c : |cos x-s| ≤ |sin x| := by
    rw [← sq_le_sq]
    nlinarith [sin_sq_add_cos_sq x, mul_nonneg h (sub_nonneg.mpr b),
      show s*cos x*(1-s*cos x) = s*cos x - cos x^2 by
        linear_combination -(cos x)^2*hs]
  rw [sin_add]
  calc
    _ = |sin y*(cos x-s)+cos y*sin x| := by congr 1; ring
    _ ≤ |sin y*(cos x-s)|+|cos y*sin x| := abs_add_le _ _
    _ ≤ 1*|sin x|+1*|sin x| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (abs_sin_le_one _) c (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
    _ = _ := by ring

/-- The two derivative inequalities exclude a nonsymmetric critical offset. -/
theorem stationary {x y a b c d : ℝ} (hd : 0 < d)
    (hb : 0 ≤ b) (gap : b*c < a*d)
    (one : a*|sin x| ≤ b*|sin y|) (two : d*|sin y| ≤ c*|sin x|) :
    sin x = 0 ∧ sin y = 0 := by
  have z : a*d*|sin x| ≤ b*c*|sin x| := by
    linarith [mul_le_mul_of_nonneg_left one hd.le, mul_le_mul_of_nonneg_left two hb]
  have h : sin x = 0 := by
    by_contra e
    exact (not_lt_of_ge z) (mul_lt_mul_of_pos_right gap (abs_pos.mpr e))
  refine ⟨h, ?_⟩
  rw [h, abs_zero, mul_zero] at two
  exact by_contra fun e => (not_lt_of_ge two) (mul_pos hd (abs_pos.mpr e))

/-- The two signs on the dual basis are independent modulo phase translations. -/
theorem coset {a b k i j : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a*(i/(2*a)) = i/2 ∧ b*((j*a+i*k)/(2*a*b)) - k*(i/(2*a)) = j/2 := by
  constructor
  · field_simp
  · field_simp
    ring

end RadiativeLaw
